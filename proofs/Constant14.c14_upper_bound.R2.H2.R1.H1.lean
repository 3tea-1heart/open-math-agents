import OMAReductions.R_Constant14_c14_upper_bound_R2_H2_R1
import Mathlib

/-!
# The standard and internal history arguments

The table does not halt externally. Use soundness to rule out a proof
of its history. In arbitrary ZFC models, interpret the computation on
the model's own time axis to prove the implication from halting.
-/
section

-- Credit: @oneski
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L4-L2869 (via LTS Wiki)
-- The verified K230 program and model argument are from the cited sibling proof.

/- The K230 machine never halts. The table is decoded as a register program that enumerates
the theorems of a small calculus. Every enumerated code is true in
the model `ZFSet.{0}`, and the halting state needs a derivation of a false code.
Structure of the calculus: E. Glazer, k230-rocq, a8312f0ca703bc81baac16695a437a7d3788f690. -/

namespace C14External

section T1
namespace K230
open Relation

def hx : ℕ := 0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b

def wd (q : ℕ) (b : Bool) : ℕ := (hx >>> (10 * (2 * q + cond b 1 0))) % 1024
def nx (q : ℕ) (b : Bool) : ℕ := wd q b / 4
def wr (q : ℕ) (b : Bool) : Bool := Nat.beq (wd q b / 2 % 2) 1
def mv (q : ℕ) (b : Bool) : Bool := Nat.beq (wd q b % 2) 1

def bf (b : Bool) : Fin 2 := cond b 1 0

def tp (l r : List Bool) : ℤ → Fin 2
  | .ofNat n => bf (r.getD n false)
  | .negSucc n => bf (l.getD n false)

open Turing in
def stp (c : Fin 231 × (ℤ → Fin 2)) : Option (Fin 231 × (ℤ → Fin 2)) :=
  let table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir := fun q b =>
    let w := (hx >>> (10 * (2 * q.val + b.val))) % 1024
    (Fin.ofNat 231 (w / 4), Fin.ofNat 2 (w / 2), if w % 2 = 0 then .left else .right)
  if h : c.1.val < 230 then
    let (target, written, dir) := table ⟨c.1.val, h⟩ (c.2 0)
    let offset : ℤ := match dir with | .left => -1 | .right => 1
    some (target, fun i => Function.update c.2 0 written (i + offset))
  else none

abbrev Cn := Fin 231 × (ℤ → Fin 2)

def C (q : ℕ) (l r : List Bool) : Cn := (Fin.ofNat 231 q, tp l r)
def Z (q : ℕ) : List Bool → List Bool → Cn
  | [], r => C q [] (false :: r)
  | x :: l, r => C q l (x :: r)

theorem Z_cons (q x l r) : Z q (x :: l) r = C q l (x :: r) := rfl
theorem Z_nil (q r) : Z q [] r = C q [] (false :: r) := rfl

theorem C_nil_r (q l) : C q l [] = C q l [false] := by
  unfold C; congr 1; funext i
  rcases i with n | n
  · cases n <;> simp [tp]
  · rfl

def Rs (c d : Cn) : Prop := stp c = some d
abbrev Rt := ReflTransGen Rs
abbrev Rp := TransGen Rs

theorem bf_ofNat (w : ℕ) : Fin.ofNat 2 (w / 2) = bf (Nat.beq (w / 2 % 2) 1) := by
  rcases Nat.mod_two_eq_zero_or_one (w / 2) with h | h
  · rw [h]; apply Fin.ext; simp [bf, h]; rfl
  · rw [h]; apply Fin.ext; simp [bf, h]; try rfl

theorem bf_val (b : Bool) : (bf b).val = cond b 1 0 := by cases b <;> rfl

theorem step_R {q : ℕ} {b : Bool} (hq : q < 230) (hm : mv q b = true) (l r : List Bool) :
    Rs (C q l (b :: r)) (C (nx q b) (wr q b :: l) r) := by
  have hv : (Fin.ofNat 231 q).val = q := by simp; omega
  unfold Rs stp C
  simp only [hv, hq, dif_pos]
  have h0 : tp l (b :: r) 0 = bf b := rfl
  have hm' : ¬ ((hx >>> (10 * (2 * q + cond b 1 0))) % 1024 % 2 = 0) := by
    have := Nat.eq_of_beq_eq_true hm; unfold wd at this; omega
  simp only [h0, bf_val, if_neg hm', bf_ofNat]
  congr 2
  funext i
  rcases i with n | n
  · have : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
    simp only [this]
    rw [Function.update_of_ne (by simp; omega)]
    simp [tp]
  · cases n with
    | zero =>
      have : (Int.negSucc 0 + 1 : ℤ) = 0 := rfl
      simp only [this, Function.update_self]; simp [tp]; rfl
    | succ n =>
      have : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := rfl
      simp only [this]
      rw [Function.update_of_ne (by simp)]
      simp [tp]

theorem step_L {q : ℕ} {b : Bool} (hq : q < 230) (hm : mv q b = false) (l r : List Bool) :
    Rs (C q l (b :: r)) (Z (nx q b) l (wr q b :: r)) := by
  have hv : (Fin.ofNat 231 q).val = q := by simp; omega
  have key : ∀ x l', (∀ n, l.getD n false = (x :: l').getD n false) →
      Rs (C q l (b :: r)) (C (nx q b) l' (x :: wr q b :: r)) := by
    intro x l' hl
    unfold Rs stp C
    simp only [hv, hq, dif_pos]
    have h0 : tp l (b :: r) 0 = bf b := rfl
    have hm' : ((hx >>> (10 * (2 * q + cond b 1 0))) % 1024 % 2 = 0) := by
      rcases Nat.mod_two_eq_zero_or_one (wd q b) with h | h
      · exact h
      · exfalso; unfold mv at hm; rw [h] at hm; simp at hm
    simp only [h0, bf_val, if_pos hm', bf_ofNat]
    congr 2
    funext i
    rcases i with n | n
    · rcases n with _ | _ | n
      · have : (Int.ofNat 0 + -1 : ℤ) = Int.negSucc 0 := rfl
        simp only [this]
        rw [Function.update_of_ne (by simp)]
        have := hl 0
        simp only [tp, this]; rfl
      · have : (Int.ofNat (0 + 1) + -1 : ℤ) = 0 := rfl
        simp only [this, Function.update_self]; simp [tp]; rfl
      · have : (Int.ofNat (n + 1 + 1) + -1 : ℤ) = Int.ofNat (n + 1) := by simp
        simp only [this]
        rw [Function.update_of_ne (by simp; omega)]
        simp [tp]
    · have : (Int.negSucc n + -1 : ℤ) = Int.negSucc (n + 1) := by omega
      simp only [this]
      rw [Function.update_of_ne (by simp)]
      have := hl (n + 1)
      simp only [tp, this]; simp
  cases l with
  | nil => exact key false [] (by intro n; cases n <;> simp)
  | cons x l => exact key x l (fun _ => rfl)

theorem tp_pad (l r : List Bool) (n : ℕ) : tp (l ++ List.replicate n false) r = tp l r := by
  funext i
  rcases i with k | k
  · rfl
  · simp only [tp]; congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
    split
    · rfl
    · rename_i h
      rw [List.getElem?_eq_none (by omega)]
      split <;> rfl

theorem C_pad (q l r n) : C q (l ++ List.replicate n false) r = C q l r := by
  unfold C; rw [tp_pad]

/-- transition facts -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L148-L148 (via LTS Wiki)
def TR (q : ℕ) (b w : Bool) (q' : ℕ) : Prop := q < 230 ∧ mv q b = true ∧ wr q b = w ∧ nx q b = q'
def TL (q : ℕ) (b w : Bool) (q' : ℕ) : Prop := q < 230 ∧ mv q b = false ∧ wr q b = w ∧ nx q b = q'
instance (q b w q') : Decidable (TR q b w q') := by unfold TR; infer_instance
instance (q b w q') : Decidable (TL q b w q') := by unfold TL; infer_instance

theorem sR1 {q b w q'} (h : TR q b w q') (l r) : Rs (C q l (b :: r)) (C q' (w :: l) r) := by
  obtain ⟨h1, h2, rfl, rfl⟩ := h; exact step_R h1 h2 l r
theorem sL1 {q b w q'} (h : TL q b w q') (l r) : Rs (C q l (b :: r)) (Z q' l (w :: r)) := by
  obtain ⟨h1, h2, rfl, rfl⟩ := h; exact step_L h1 h2 l r

theorem goR {q b w q'} (h : TR q b w q') {l r X} (k : Rt (C q' (w :: l) r) X) :
    Rt (C q l (b :: r)) X := .head (sR1 h l r) k
theorem goL {q b w q'} (h : TL q b w q') {l r X} (k : Rt (Z q' l (w :: r)) X) :
    Rt (C q l (b :: r)) X := .head (sL1 h l r) k

abbrev rp (n : ℕ) (b : Bool) := List.replicate n b

theorem rp_comm (b : Bool) (n : ℕ) (l : List Bool) : rp n b ++ b :: l = b :: (rp n b ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rp, List.replicate_succ, List.cons_append] at *; rw [ih]

theorem scanR {q b w} (h : TR q b w q) (n : ℕ) : ∀ l r,
    Rt (C q l (rp n b ++ r)) (C q (rp n w ++ l) r) := by
  induction n with
  | zero => intro l r; exact .refl
  | succ n ih =>
    intro l r
    refine goR h ?_
    have := ih (w :: l) r
    rwa [rp_comm] at this

theorem scanL {q b w} (h : TL q b w q) (n : ℕ) : ∀ l r,
    Rt (Z q (rp n b ++ l) r) (Z q l (rp n w ++ r)) := by
  induction n with
  | zero => intro l r; exact .refl
  | succ n ih =>
    intro l r
    refine goL h ?_
    have := ih l (w :: r)
    rwa [rp_comm] at this

/- local windows -/
abbrev Cf := Bool × ℕ × List Bool × List Bool
def cf (c : Cf) (L R : List Bool) : Cn :=
  cond c.1 (Z c.2.1 (c.2.2.1 ++ L) (c.2.2.2 ++ R)) (C c.2.1 (c.2.2.1 ++ L) (c.2.2.2 ++ R))

def sx : Cf → Option Cf
  | (true, q, a :: l, r) => some (false, q, l, a :: r)
  | (true, _, [], _) => none
  | (false, q, l, b :: r) =>
    bif Nat.blt q 230 then
      (bif mv q b then some (false, nx q b, wr q b :: l, r) else some (true, nx q b, l, wr q b :: r))
    else none
  | (false, _, _, []) => none

def reach : ℕ → Cf → Cf → Bool
  | 0, c, t => decide (c = t)
  | n + 1, c, t => if c = t then true else match sx c with
    | some d => reach n d t
    | none => false

theorem sx_sound (c d : Cf) (h : sx c = some d) (L R) : Rt (cf c L R) (cf d L R) := by
  obtain ⟨o, q, l, r⟩ := c
  cases o with
  | true =>
    cases l with
    | nil => simp [sx] at h
    | cons a l => simp only [sx, Option.some.injEq] at h; subst h; exact .refl
  | false =>
    cases r with
    | nil => simp [sx] at h
    | cons b r =>
      simp only [sx] at h
      cases hq : Nat.blt q 230 with
      | false => rw [hq] at h; simp at h
      | true =>
        have hq' : q < 230 := by simpa using hq
        rw [hq] at h
        cases hm : mv q b with
        | true =>
          rw [hm] at h; simp only [cond_true, Option.some.injEq] at h; subst h
          exact .single (step_R hq' hm _ _)
        | false =>
          rw [hm] at h; simp only [cond_true, cond_false, Option.some.injEq] at h; subst h
          exact .single (step_L hq' hm _ _)

theorem win : ∀ (n : ℕ) (c t : Cf), reach n c t = true → ∀ L R, Rt (cf c L R) (cf t L R)
  | 0, c, t, h, L, R => by simp only [reach, decide_eq_true_eq] at h; subst h; exact .refl
  | n + 1, c, t, h, L, R => by
    unfold reach at h
    split at h
    · rename_i e; subst e; exact .refl
    · split at h
      · rename_i d hd
        exact (sx_sound c d hd L R).trans (win n d t h L R)
      · simp at h

/- the return to the left marker -/
def fine : ℕ → List Bool → Prop
  | _, [] => True
  | _, true :: l => fine 0 l
  | k, false :: l => k + 1 < 8 ∧ fine (k + 1) l
def fine1 : List Bool → Prop
  | [] => True
  | true :: l => fine 0 l
  | false :: l => fine1 l

theorem fine_mono : ∀ (l : List Bool) {j k : ℕ}, j ≤ k → fine k l → fine j l
  | [], _, _, _, _ => trivial
  | true :: _, _, _, _, h => h
  | false :: l, j, k, hjk, h => ⟨by have := h.1; omega, fine_mono l (by omega) h.2⟩
theorem fine_fine1 : ∀ (l : List Bool) {k : ℕ}, fine k l → fine1 l
  | [], _, _ => trivial
  | true :: _, _, h => h
  | false :: l, _, h => fine_fine1 l h.2
theorem fine_app : ∀ (a l : List Bool) {k : ℕ}, fine k (a ++ l) → fine 0 l
  | [], l, _, h => fine_mono l (by omega) h
  | true :: a, l, _, h => fine_app a l h
  | false :: a, l, _, h => fine_app a l h.2
theorem fine_ones (n : ℕ) (l : List Bool) (h : fine 0 l) : fine 0 (rp n true ++ l) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih
theorem fine1_zeros (n : ℕ) (l : List Bool) (h : fine1 l) : fine1 (rp n false ++ l) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih

def cz (k : ℕ) : ℕ := [2, 3, 5, 9, 15, 23, 34, 50].getD k 0

def A (p R : List Bool) : Cn := C 84 [true] (p.reverse ++ R)

theorem cz_true : ∀ k < 8, TL (cz k) true true 2 := by decide +kernel
theorem cz_false : ∀ k < 7, TL (cz k) false false (cz (k + 1)) := by decide +kernel

theorem last (R : List Bool) : Rt (Z 2 [] (true :: R)) (C 84 [true] R) := by
  have h := win 60 (false, 2, rp 12 false, [false, true]) (false, 84, true :: rp 13 false, [])
    (by decide +kernel) [] R
  simp only [cf, cond_false, List.append_nil] at h
  have e1 := C_pad 2 [] ([false, true] ++ R) 12
  have e2 := C_pad 84 [true] ([] ++ R) 13
  simp only [List.nil_append, List.cons_append] at e1 e2 h
  rw [e1, e2] at h
  exact h

theorem ret : ∀ (L : List Bool) (k : ℕ) (R : List Bool), k < 8 → fine k L →
    Rp (Z (cz k) (L ++ [true]) R) (A L R)
  | [], k, R, hk, _ => .head' (sL1 (cz_true k hk) _ _) (last R)
  | true :: L, k, R, hk, h => by
    have := ret L 0 (true :: R) (by omega) h
    simp only [A, List.reverse_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact .head (sL1 (cz_true k hk) _ _) this
  | false :: L, k, R, hk, h => by
    have := ret L (k + 1) (false :: R) h.1 h.2
    simp only [A, List.reverse_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact .head (sL1 (cz_false k (by have := h.1; omega)) _ _) this

theorem ret1 : ∀ (L : List Bool) (R : List Bool), fine1 L →
    Rp (Z 1 (L ++ [true]) R) (A L R)
  | [], R, _ => .head' (sL1 (q' := 2) (w := true) (by decide +kernel) _ _) (last R)
  | true :: L, R, h => by
    have := ret L 0 (true :: R) (by omega) h
    simp only [A, List.reverse_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact .head (sL1 (q' := 2) (w := true) (by decide +kernel) _ _) this
  | false :: L, R, h => by
    have := ret1 L (false :: R) h
    simp only [A, List.reverse_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact .head (sL1 (q' := 1) (w := false) (by decide +kernel) _ _) this

/- incrementing the path -/
def incr : List Bool → List Bool
  | [] => []
  | false :: l => true :: l
  | true :: l => false :: incr l

theorem incr_length : ∀ l, (incr l).length = l.length
  | [] => rfl
  | false :: _ => rfl
  | true :: l => by simp [incr, incr_length l]

theorem fine_incr1 : ∀ l, fine 0 l → fine1 (incr l)
  | [], _ => trivial
  | false :: l, h => fine_mono l (by omega) h.2
  | true :: l, h => fine_incr1 l h

theorem tail6 (a m : ℕ) (l R : List Bool) :
    Rt (C 6 l (rp a false ++ (rp (m + 1) true ++ false :: R)))
      (Z 1 (rp (a + m) false ++ l) (true :: false :: R)) := by
  refine (scanR (q := 6) (b := false) (w := false) (by decide +kernel) a _ _).trans ?_
  refine goR (w := false) (q' := 10) (by decide +kernel) ?_
  refine (scanR (q := 10) (b := true) (w := false) (by decide +kernel) m _ _).trans ?_
  refine goL (w := false) (q' := 16) (by decide +kernel) ?_
  rw [rp_comm]
  refine goL (w := true) (q' := 1) (by decide +kernel) ?_
  rw [← List.append_assoc, rp, rp, List.replicate_append_replicate, Nat.add_comm]

theorem rev_rp (n : ℕ) (b : Bool) : (rp n b).reverse = rp n b := List.reverse_replicate ..

theorem inc4 : ∀ (q : List Bool) (a m : ℕ) (R : List Bool), fine 0 q → ∃ z, a + m ≤ z ∧
    Rp (Z 4 (q ++ [true]) (rp a false ++ (rp (m + 1) true ++ false :: R)))
      (A (incr q) (rp z false ++ true :: false :: R))
  | [], a, m, R, _ => by
    refine ⟨a + 1 + m, by omega, ?_⟩
    have h1 := ret1 (rp (a + 1 + m) false) (true :: false :: R)
      (by simpa using fine1_zeros (a + 1 + m) [] trivial)
    refine .trans_right (goL (w := false) (q' := 4) (by decide +kernel)
      (goR (w := true) (q' := 6) (by decide +kernel) (tail6 (a + 1) m [true] R))) ?_
    simpa [A, incr] using h1
  | false :: q, a, m, R, h => by
    refine ⟨a + m, le_rfl, ?_⟩
    have h1 := ret1 (rp (a + m) false ++ true :: q) (true :: false :: R)
      (fine1_zeros _ _ (fine_mono q (by omega) h.2))
    refine .trans_right (goR (w := true) (q' := 6) (by decide +kernel) (tail6 a m _ R)) ?_
    simpa [A, incr] using h1
  | true :: q, a, m, R, h => by
    obtain ⟨z, hz, h1⟩ := inc4 q (a + 1) m R h
    obtain ⟨z, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
    refine ⟨z, by omega, ?_⟩
    refine .trans_right (goL (w := false) (q' := 4) (by decide +kernel) .refl) ?_
    have e : A (incr (true :: q)) (rp z false ++ true :: false :: R) =
        A (incr q) (rp (z + 1) false ++ true :: false :: R) := by
      simp [A, incr, List.replicate_succ]
    rw [e]; exact h1

end K230
end T1

section T2
namespace K230
open Relation

/- registers on the tape -/
def sR : List ℕ → List Bool
  | [] => []
  | v :: vs => false :: true :: (rp v true ++ sR vs)
def sM : ℕ → List ℕ → List Bool
  | _, [] => []
  | 0, v :: vs => false :: false :: (rp v true ++ sR vs)
  | r + 1, v :: vs => false :: true :: (rp v true ++ sM r vs)
def incL : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, v :: vs => (v + 1) :: vs
  | r + 1, v :: vs => v :: incL r vs
def decL : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, v :: vs => (v - 1) :: vs
  | r + 1, v :: vs => v :: decL r vs

def sk (r : ℕ) : ℕ := [51, 36, 25, 48, 32, 33, 22, 55, 60].getD r 0

theorem sk_self : ∀ r < 9, TR (sk r) true true (sk r) := by decide +kernel
theorem sk_next : ∀ r < 8, TR (sk (r + 1)) false false (sk r) := by decide +kernel

theorem mark : ∀ (r : ℕ) (vs : List ℕ), r < 9 → r < vs.length → ∀ l,
    ∃ s, (s = 1 ∨ s = 3) ∧ Rt (C (sk r) l (sR vs)) (Z s l (sM r vs))
  | _, [], _, h, _ => by simp at h
  | 0, v :: vs, _, _, l => by
    refine ⟨1, .inl rfl, ?_⟩
    refine goR (w := false) (q' := 16) (by decide +kernel) ?_
    refine goL (w := false) (q' := 1) (by decide +kernel) ?_
    exact goL (w := false) (q' := 1) (by decide +kernel) .refl
  | r + 1, v :: vs, h9, h, l => by
    obtain ⟨s, hs, h1⟩ := mark r vs (by omega) (by simpa using h) (rp (v + 1) true ++ false :: l)
    refine ⟨3, .inr rfl, ?_⟩
    refine goR (sk_next r (by omega)) ?_
    refine (scanR (sk_self r (by omega)) (v + 1) _ _).trans (h1.trans ?_)
    have h2 : TL s true true 2 := by rcases hs with rfl | rfl <;> decide +kernel
    refine goL h2 ?_
    refine (scanL (q := 2) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine goL (w := false) (q' := 3) (by decide +kernel) ?_
    rw [rp_comm]; exact .refl

theorem back40 (v : ℕ) (l Y : List Bool) :
    Rt (Z 40 (rp (v + 1) true ++ false :: l) Y) (Z 40 l (false :: true :: (rp v true ++ Y))) := by
  refine goL (w := true) (q' := 54) (by decide +kernel) ?_
  refine (scanL (q := 54) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
  refine goL (w := false) (q' := 40) (by decide +kernel) ?_
  rw [rp_comm]

theorem carry1 (v : ℕ) (l X : List Bool) :
    Rt (C 0 l (false :: true :: (rp v true ++ X))) (C 0 (rp v true ++ false :: true :: l) X) := by
  refine goR (w := true) (q' := 94) (by decide +kernel) ?_
  refine goR (w := false) (q' := 0) (by decide +kernel) ?_
  exact scanR (q := 0) (b := true) (w := true) (by decide +kernel) v _ _

theorem tailI0 (l : List Bool) : Rt (C 0 l []) (Z 40 (true :: l) (sR [1])) := by
  rw [C_nil_r]
  refine goR (w := true) (q' := 94) (by decide +kernel) ?_
  rw [C_nil_r]
  refine goR (w := false) (q' := 66) (by decide +kernel) ?_
  rw [C_nil_r]
  refine goR (w := true) (q' := 198) (by decide +kernel) ?_
  rw [C_nil_r]
  have h := win 20 (false, 198, [true, false], [false]) (true, 40, [], [false, true, true])
    (by decide +kernel) (true :: l) []
  exact h

theorem tailI : ∀ (vs : List ℕ) (l : List Bool),
    Rt (C 0 l (sR vs)) (Z 40 (true :: l) (sR (vs ++ [1])))
  | [], l => tailI0 l
  | v :: vs, l => by
    refine (carry1 v l _).trans ((tailI vs _).trans ?_)
    have := back40 v (true :: l) (sR (vs ++ [1]))
    exact this

theorem boxI : ∀ (r : ℕ) (vs : List ℕ), r < vs.length → ∀ l,
    Rt (C 64 l (sM r vs)) (Z 40 l (sR (incL r vs ++ [1])))
  | _, [], h, _ => by simp at h
  | 0, v :: vs, _, l => by
    refine goR (w := false) (q' := 74) (by decide +kernel) ?_
    refine goR (w := true) (q' := 0) (by decide +kernel) ?_
    refine (scanR (q := 0) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine (tailI vs _).trans ?_
    have := back40 (v + 1) l (sR (vs ++ [1]))
    rw [rp_comm]
    exact this
  | r + 1, v :: vs, h, l => by
    refine goR (w := false) (q' := 74) (by decide +kernel) ?_
    refine goR (w := true) (q' := 64) (by decide +kernel) ?_
    refine (scanR (q := 64) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine (boxI r vs (by simpa using h) _).trans ?_
    rw [rp_comm]
    exact back40 v l _

theorem boxP : ∀ (r : ℕ) (vs : List ℕ), r < vs.length → vs.getD r 0 ≠ 0 → ∀ l,
    Rt (C 0 l (sM r vs)) (Z 40 (true :: l) (sR (decL r vs)))
  | _, [], h, _, _ => by simp at h
  | 0, v :: vs, _, h0, l => by
    obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by simp at h0; omega⟩
    refine goR (w := true) (q' := 94) (by decide +kernel) ?_
    refine goR (w := false) (q' := 66) (by decide +kernel) ?_
    refine goL (w := true) (q' := 54) (by decide +kernel) ?_
    exact goL (w := false) (q' := 40) (by decide +kernel) .refl
  | r + 1, v :: vs, h, h0, l => by
    refine (carry1 v l _).trans ((boxP r vs (by simpa using h) (by simpa using h0) _).trans ?_)
    exact back40 v (true :: l) _

theorem boxZ : ∀ (r : ℕ) (vs : List ℕ), r + 1 < vs.length → vs.getD r 0 = 0 → ∀ l,
    Rt (C 0 l (sM r vs)) (Z 97 l (sR vs))
  | _, [], h, _, _ => by simp at h
  | 0, [v], h, _, _ => by simp at h
  | 0, v :: w :: vs, _, h0, l => by
    have : v = 0 := by simpa using h0
    subst this
    exact win 20 (false, 0, [], [false, false, false, true]) (true, 97, [], [false, true, false, true])
      (by decide +kernel) l (rp w true ++ sR vs)
  | r + 1, v :: vs, h, h0, l => by
    refine (carry1 v l _).trans ((boxZ r vs (by simpa using h) (by simpa using h0) _).trans ?_)
    refine (scanL (q := 97) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine goL (w := true) (q' := 113) (by decide +kernel) ?_
    exact goL (w := false) (q' := 97) (by decide +kernel) .refl

/- the program graph -/
inductive E | N (n : ℕ) | I (r : ℕ) | D (r : ℕ) | B (k : ℕ) | K (k : ℕ) | H
  deriving DecidableEq

def ndl : List (E × E) := [
  ((.D 8), (.B 1)),
  ((.I 6), (.K 3)),
  ((.I 8), (.N 1)),
  ((.D 0), (.N 2)),
  ((.D 6), (.K 2)),
  ((.I 0), (.N 4)),
  ((.N 3), (.N 5)),
  ((.N 0), (.N 6)),
  ((.D 6), (.B 1)),
  ((.I 6), (.K 2)),
  ((.D 7), (.N 9)),
  ((.N 8), (.N 10)),
  ((.N 11), (.K 3)),
  ((.I 7), (.N 12)),
  ((.D 8), (.N 13)),
  ((.I 8), (.K 2)),
  ((.D 7), (.N 15)),
  ((.N 14), (.N 16)),
  ((.I 3), (.K 2)),
  ((.D 6), (.N 18)),
  ((.N 17), (.N 19)),
  ((.I 4), (.K 2)),
  ((.D 6), (.N 21)),
  ((.N 17), (.N 22)),
  ((.D 1), (.N 9)),
  ((.I 1), (.K 2)),
  ((.D 2), (.N 25)),
  ((.I 7), (.N 1)),
  ((.D 1), (.N 27)),
  ((.D 6), (.N 25)),
  ((.I 7), (.N 29)),
  ((.N 30), (.K 3)),
  ((.D 6), (.N 31)),
  ((.N 28), (.N 32)),
  ((.I 2), (.K 2)),
  ((.D 7), (.N 34)),
  ((.N 33), (.N 35)),
  ((.N 26), (.N 36)),
  ((.N 24), (.N 37)),
  ((.I 1), (.N 1)),
  ((.D 4), (.N 39)),
  ((.N 40), (.N 22)),
  ((.D 5), (.N 39)),
  ((.I 5), (.K 2)),
  ((.D 6), (.N 43)),
  ((.N 42), (.N 44)),
  ((.N 38), (.N 45)),
  ((.N 41), (.N 46)),
  ((.N 38), (.N 47)),
  ((.D 2), (.N 13)),
  ((.N 49), (.N 35)),
  ((.I 1), (.I 1)),
  ((.N 51), (.N 51)),
  ((.N 52), (.K 2)),
  ((.D 7), (.N 53)),
  ((.N 33), (.N 54)),
  ((.N 50), (.N 55)),
  ((.N 56), (.N 51)),
  ((.N 48), (.N 57)),
  ((.N 17), (.N 44)),
  ((.D 3), (.N 39)),
  ((.N 60), (.N 19)),
  ((.N 38), (.N 61)),
  ((.N 62), (.N 38)),
  ((.N 17), (.N 29)),
  ((.N 64), (.N 56)),
  ((.N 63), (.N 65)),
  ((.N 38), (.N 41)),
  ((.N 67), (.N 56)),
  ((.N 66), (.N 68)),
  ((.N 59), (.N 69)),
  ((.N 67), (.N 62)),
  ((.N 71), (.N 56)),
  ((.N 46), (.N 62)),
  ((.N 56), (.N 56)),
  ((.N 73), (.N 74)),
  ((.N 56), (.I 1)),
  ((.N 67), (.N 76)),
  ((.N 62), (.N 77)),
  ((.N 63), (.N 45)),
  ((.N 79), (.N 76)),
  ((.N 51), (.N 80)),
  ((.N 78), (.N 81)),
  ((.N 56), (.N 82)),
  ((.N 75), (.N 83)),
  ((.N 72), (.N 84)),
  ((.N 70), (.N 85)),
  ((.N 58), (.I 1)),
  ((.N 74), (.N 67)),
  ((.N 87), (.N 88)),
  ((.N 51), (.N 89)),
  ((.N 71), (.N 57)),
  ((.N 38), (.I 1)),
  ((.N 92), (.N 56)),
  ((.N 57), (.N 93)),
  ((.N 93), (.N 94)),
  ((.N 95), (.N 62)),
  ((.N 91), (.N 96)),
  ((.N 90), (.N 97)),
  ((.N 48), (.N 76)),
  ((.N 88), (.N 73)),
  ((.N 99), (.N 100)),
  ((.N 57), (.N 56)),
  ((.N 102), (.N 87)),
  ((.N 91), (.N 103)),
  ((.N 46), (.N 104)),
  ((.N 78), (.N 80)),
  ((.N 106), (.N 100)),
  ((.N 105), (.N 107)),
  ((.N 51), (.N 108)),
  ((.N 56), (.N 57)),
  ((.N 109), (.N 110)),
  ((.N 102), (.N 111)),
  ((.N 101), (.N 112)),
  ((.N 83), (.N 113)),
  ((.N 91), (.N 88)),
  ((.N 58), (.N 115)),
  ((.N 87), (.N 96)),
  ((.N 116), (.N 117)),
  ((.N 114), (.N 118)),
  ((.N 98), (.N 119)),
  ((.N 73), (.N 76)),
  ((.N 62), (.N 121)),
  ((.N 46), (.N 121)),
  ((.N 123), (.N 71)),
  ((.N 56), (.N 124)),
  ((.N 71), (.N 106)),
  ((.N 73), (.N 73)),
  ((.N 127), (.N 121)),
  ((.N 110), (.N 128)),
  ((.N 56), (.N 93)),
  ((.N 93), (.N 130)),
  ((.N 131), (.N 95)),
  ((.N 129), (.N 132)),
  ((.N 126), (.N 133)),
  ((.N 125), (.N 134)),
  ((.N 110), (.N 132)),
  ((.N 136), (.N 136)),
  ((.N 110), (.N 137)),
  ((.N 135), (.N 138)),
  ((.N 122), (.N 139)),
  ((.N 99), (.N 103)),
  ((.N 62), (.N 141)),
  ((.N 99), (.N 142)),
  ((.N 62), (.N 87)),
  ((.D 3), (.N 27)),
  ((.N 131), (.N 145)),
  ((.N 131), (.N 146)),
  ((.N 102), (.N 147)),
  ((.N 144), (.N 148)),
  ((.D 5), (.K 2)),
  ((.N 44), (.I 5)),
  ((.N 150), (.N 151)),
  ((.D 6), (.N 152)),
  ((.D 5), (.K 1)),
  ((.N 154), (.B 1)),
  ((.D 5), (.N 155)),
  ((.N 153), (.N 156)),
  ((.D 1), (.K 1)),
  ((.N 157), (.N 158)),
  ((.D 4), (.N 43)),
  ((.N 10), (.N 160)),
  ((.N 159), (.N 161)),
  ((.N 162), (.N 159)),
  ((.N 149), (.N 163)),
  ((.N 143), (.N 164)),
  ((.N 140), (.N 165)),
  ((.N 120), (.N 166)),
  ((.N 86), (.N 167)),
  ((.N 58), (.N 168)),
  ((.N 169), (.B 1)),
  ((.D 3), (.N 170)),
  ((.N 157), (.H)),
  ((.N 50), (.N 44)),
  ((.N 172), (.N 173)),
  ((.I 6), (.N 174)),
  ((.N 171), (.N 175)),
  ((.N 176), (.B 1)),
  ((.D 3), (.N 177)),
  ((.N 178), (.N 46)),
  ((.N 179), (.B 1)),
  ((.D 3), (.N 180)),
  ((.N 68), (.N 24)),
  ((.N 157), (.N 67)),
  ((.N 182), (.N 183)),
  ((.N 181), (.N 184)),
  ((.N 23), (.N 185)),
  ((.N 20), (.N 186)),
  ((.N 7), (.N 187))]

def infl : List (ℕ × List Bool × ℕ × ℕ) := [
  (27, [false], 2, 2),
  (62, [true, true], 37, 0),
  (138, [true, false], 4, 0),
  (127, [false], 3, 1),
  (13, [true], 4, 0),
  (8, [true], 3, 0),
  (110, [], 2, 0),
  (95, [], 1, 1),
  (108, [false], 35, 2),
  (42, [true], 36, 0),
  (109, [], 35, 1),
  (93, [], 34, 1),
  (83, [true, true], 33, 0),
  (73, [true], 32, 0),
  (123, [false], 21, 5),
  (138, [true, true], 22, 0),
  (124, [true], 21, 0),
  (104, [], 20, 4),
  (141, [true], 31, 0),
  (128, [], 30, 0),
  (111, [], 2, 1),
  (126, [true], 32, 0),
  (107, [], 31, 0),
  (92, [], 3, 1),
  (28, [], 32, 5),
  (57, [true], 39, 0),
  (43, [false], 33, 1),
  (79, [true], 36, 0),
  (70, [], 35, 2),
  (81, [true], 38, 0),
  (91, [], 37, 1),
  (80, [true, true], 36, 0),
  (71, [true], 35, 0),
  (58, [], 34, 1),
  (72, [true], 35, 0),
  (59, [], 34, 0),
  (44, [], 33, 0),
  (29, [], 32, 0),
  (19, [], 31, 4),
  (46, [true], 33, 0),
  (130, [false], 31, 2),
  (114, [], 30, 1),
  (30, [], 32, 1),
  (47, [true], 33, 0),
  (31, [], 32, 1),
  (20, [], 31, 0),
  (12, [], 30, 3),
  (65, [], 29, 0),
  (85, [], 28, 3),
  (72, [false, false], 31, 5),
  (105, [false], 30, 4),
  (99, [], 34, 4),
  (160, [], 33, 1),
  (139, [true], 32, 0),
  (125, [], 31, 0),
  (106, [], 30, 0),
  (90, [], 29, 3),
  (86, [], 28, 2),
  (76, [], 27, 2),
  (69, [false], 16, 3),
  (194, [false], 30, 1),
  (179, [], 29, 0),
  (166, [], 28, 3),
  (165, [], 27, 2),
  (89, [], 19, 1),
  (78, [], 18, 0),
  (145, [], 17, 1),
  (98, [], 27, 3),
  (146, [], 17, 2),
  (131, [], 16, 0),
  (115, [], 15, 2),
  (147, [], 26, 2),
  (132, [false], 16, 1),
  (149, [], 25, 2),
  (150, [], 26, 2),
  (201, [], 17, 1),
  (175, [true], 27, 0),
  (188, [true], 26, 0),
  (177, [], 25, 2),
  (188, [false], 26, 1),
  (176, [], 25, 0),
  (181, [], 20, 0),
  (168, [], 19, 0),
  (151, [], 18, 2),
  (202, [], 16, 0),
  (203, [], 15, 0),
  (204, [], 14, 1),
  (182, [], 26, 1),
  (183, [], 25, 1),
  (134, [], 18, 0),
  (205, [], 17, 3),
  (186, [], 25, 1),
  (175, [false], 25, 3),
  (184, [], 24, 2),
  (153, [true], 23, 0),
  (180, [], 22, 1),
  (199, [], 19, 0),
  (206, [], 17, 0),
  (207, [], 16, 2),
  (155, [], 20, 2),
  (171, [], 24, 0),
  (152, [], 19, 1),
  (153, [false], 26, 1),
  (173, [], 25, 0),
  (117, [], 24, 0),
  (136, [], 23, 1),
  (158, [], 24, 1),
  (154, [], 23, 0),
  (148, [], 22, 0),
  (169, [], 21, 1),
  (157, [], 22, 2),
  (170, [], 20, 0),
  (101, [], 19, 0),
  (119, [], 18, 0),
  (174, [], 17, 1),
  (187, [], 19, 0),
  (133, [], 18, 1),
  (208, [], 18, 0),
  (209, [], 17, 0),
  (210, [], 16, 0),
  (211, [], 15, 1),
  (189, [true], 23, 0),
  (212, [], 17, 2),
  (190, [], 21, 1),
  (213, [], 20, 0),
  (214, [], 19, 2),
  (215, [], 20, 1),
  (189, [false], 23, 1),
  (178, [], 22, 0),
  (216, [], 21, 1),
  (185, [], 23, 0),
  (172, [], 22, 1),
  (167, [], 21, 0),
  (217, [], 20, 0),
  (218, [], 19, 0),
  (219, [], 18, 1),
  (200, [], 20, 1),
  (220, [], 19, 0),
  (221, [], 18, 0),
  (222, [], 17, 0),
  (223, [], 16, 1),
  (118, [], 19, 0),
  (159, [], 18, 0),
  (224, [], 17, 1),
  (191, [], 19, 2),
  (194, [true], 22, 0),
  (192, [], 21, 0),
  (116, [], 20, 0),
  (100, [], 19, 0),
  (135, [], 18, 1),
  (120, [false, true], 24, 1),
  (121, [], 24, 0),
  (102, [true], 23, 0),
  (87, [], 22, 4),
  (122, [false], 24, 1),
  (103, [true, true, false], 23, 0),
  (88, [true, false], 22, 0),
  (77, [false], 21, 3),
  (122, [true], 21, 0),
  (196, [], 20, 2),
  (130, [true], 21, 0),
  (197, [], 20, 0),
  (195, [], 19, 1),
  (193, [], 18, 0),
  (225, [], 17, 0),
  (226, [], 16, 0),
  (227, [], 15, 0),
  (228, [], 14, 0),
  (229, [], 13, 0),
  (67, [], 12, 1),
  (52, [true, false], 11, 0),
  (37, [false], 10, 2),
  (68, [], 12, 1),
  (69, [true], 12, 0),
  (53, [], 11, 0),
  (38, [], 10, 0),
  (26, [], 9, 1),
  (18, [true, false], 8, 0),
  (11, [false], 7, 2),
  (7, [], 6, 1),
  (162, [true, false], 5, 0),
  (142, [false], 4, 1),
  (163, [], 5, 1),
  (164, [], 5, 0),
  (143, [], 4, 0),
  (129, [], 3, 0),
  (112, [], 2, 0),
  (96, [], 1, 0),
  (84, [], 0, 0)]
end K230
end T2

section T3
namespace K230
open Relation

def nd (n : ℕ) : E × E := ndl.getD n (.H, .H)
def inf (n : ℕ) : ℕ × List Bool × ℕ × ℕ := infl.getD n (0, [], 0, 0)
def stt (n : ℕ) : ℕ := (inf n).1
def lbk (n : ℕ) : List Bool := (inf n).2.1
def dep (n : ℕ) : ℕ := (inf n).2.2.1
def zr (n : ℕ) : ℕ := (inf n).2.2.2
def phys (r : ℕ) : ℕ := [6, 2, 0, 4, 3, 7, 8, 5, 1].getD r 0

def strip (b : Bool) : ℕ → List Bool → List Bool
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, x :: l => if x = b then strip b k l else strip b (k + 1) l
/-- strip inside a window -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L906-L909 (via LTS Wiki)
def sw (b : Bool) : ℕ → List Bool → Option (List Bool)
  | 0, l => some l
  | _ + 1, [] => none
  | k + 1, x :: l => if x = b then sw b k l else sw b (k + 1) l

theorem sw_strip (b : Bool) : ∀ (l : List Bool) (k : ℕ) (s L : List Bool), sw b k l = some s →
    strip b k (l ++ L) = s ++ L
  | l, 0, s, L, h => by
    have : l = s := by cases l <;> simpa [sw] using h
    subst this; cases l <;> cases L <;> rfl
  | [], k + 1, s, L, h => by simp [sw] at h
  | x :: l, k + 1, s, L, h => by
    simp only [sw] at h
    simp only [List.cons_append, strip]
    split
    · rename_i e; rw [if_pos e] at h; exact sw_strip b l k s L h
    · rename_i e; rw [if_neg e] at h; exact sw_strip b l (k + 1) s L h

theorem strip_len (b : Bool) : ∀ (l : List Bool) (k : ℕ), (strip b k l).length ≤ l.length
  | l, 0 => by cases l <;> simp [strip]
  | [], k + 1 => by simp [strip]
  | x :: l, k + 1 => by
    simp only [strip]; split
    · exact (strip_len b l k).trans (by simp)
    · exact (strip_len b l (k + 1)).trans (by simp)

def z8 := rp 8 false
def chk (n : ℕ) (b : Bool) : E → Bool
  | .N m => reach 60 (false, stt n, lbk n, [b]) (false, stt m, b :: lbk n, []) &&
      decide ((b :: lbk n).take (lbk m).length = lbk m) && decide (dep n + 1 ≤ dep m) &&
      (b || decide (zr n + 1 ≤ zr m)) && decide (m < 189)
  | .I r => decide (r < 9) &&
      reach 60 (false, stt n, lbk n, b :: z8) (false, 35, b :: lbk n, z8) &&
      reach 60 (false, stt n, lbk n, b :: rp 8 true) (false, sk (phys r), false :: b :: lbk n, rp 7 true) &&
      reach 60 (false, stt n, lbk n, b :: false :: rp 7 true) (false, 64, false :: false :: b :: lbk n, rp 6 true)
  | .D r => decide (r < 9) && !b &&
      reach 60 (false, stt n, lbk n, b :: z8) (false, 35, b :: lbk n, z8) &&
      reach 60 (false, stt n, lbk n, b :: rp 8 true) (false, sk (phys r), false :: b :: lbk n, rp 7 true) &&
      reach 60 (false, stt n, lbk n, b :: false :: rp 7 true) (false, 0, false :: false :: b :: lbk n, rp 6 true)
  | .B k => match sw false k (b :: lbk n) with
    | some s => reach 60 (false, stt n, lbk n, b :: z8) (true, 4, s, rp (9 + (lbk n).length - s.length) false)
        && decide (s.length ≤ 9 + (lbk n).length)
    | none => false
  | .K k => match sw true k (b :: lbk n) with
    | some s => (List.range 4).any fun i =>
        reach 60 (false, stt n, lbk n, b :: z8) (true, 1, rp i false ++ s, rp (9 + (lbk n).length - s.length - i) false)
        && decide (s.length + i ≤ 9 + (lbk n).length)
    | none => false
  | .H => true

theorem chk_all : ∀ n < 189, (chk n false (nd n).1 && chk n true (nd n).2 &&
    decide (dep n ≤ 39) && decide (zr n ≤ 5)) = true := by decide +kernel

inductive W : List Bool → E → Prop
  | root : W [] (.N 188)
  | car {l n} : W l (.N n) → W (false :: l) (nd n).1
  | cdr {l n} : W l (.N n) → W (true :: l) (nd n).2

def WI (l : List Bool) (n : ℕ) : Prop :=
  n < 189 ∧ (∃ L, l = lbk n ++ L) ∧ l.length ≤ dep n ∧ fine (7 - zr n) l ∧
    ∀ R, Rt (A l R) (C (stt n) (l ++ [true]) R)

theorem A_cons (b l R) : A (b :: l) R = A l (b :: R) := by simp [A]

theorem WI_root : WI [] 188 :=
  ⟨by omega, ⟨[], by decide +kernel⟩, by simp, trivial, fun R => by
    have : stt 188 = 84 := by decide +kernel
    rw [this]; exact .refl⟩

theorem local_run {l n} (h : WI l n) {t : Cf} {w : List Bool} {k : ℕ}
    (hr : reach k (false, stt n, lbk n, w) t = true) :
    ∃ L, l = lbk n ++ L ∧ ∀ R, Rt (A l (w ++ R)) (cf t (L ++ [true]) R) := by
  obtain ⟨-, ⟨L, rfl⟩, -, -, h5⟩ := h
  refine ⟨L, rfl, fun R => (h5 _).trans ?_⟩
  have := win _ _ _ hr (L ++ [true]) R
  simpa [cf] using this

theorem WI_step {l n m b} (h : WI l n) (hc : chk n b (.N m) = true) : WI (b :: l) m := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  obtain ⟨L, hl, hr⟩ := local_run h c1
  obtain ⟨-, -, h3, h4, -⟩ := h
  refine ⟨c5, ⟨(b :: lbk n).drop (lbk m).length ++ L, ?_⟩, ?_, ?_, ?_⟩
  · have e := List.take_append_drop (lbk m).length (b :: lbk n)
    rw [c2] at e
    rw [← List.append_assoc, e, hl]; rfl
  · simp; omega
  · cases b with
    | true => exact fine_mono l (by omega) h4
    | false =>
      simp at c4
      have hz := chk_all m c5
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      have hz := hz.2
      exact ⟨by omega, fine_mono l (by omega) h4⟩
  · intro R
    have := hr R
    rw [A_cons]
    simpa [cf, hl] using this

theorem W_inv : ∀ {l e}, W l e → ∀ n, e = .N n → WI l n := by
  intro l e h
  induction h with
  | root => intro n hn; cases hn; exact WI_root
  | @car l n _ ih =>
    intro m hm
    have h := ih n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact WI_step h (hm ▸ hc.1.1.1)
  | @cdr l n _ ih =>
    intro m hm
    have h := ih n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact WI_step h (hm ▸ hc.1.1.2)

theorem W_leaf {p e} (h : W p e) : (∃ n, e = .N n) ∨
    ∃ b l n, p = b :: l ∧ WI l n ∧ chk n b e = true := by
  cases h with
  | root => exact .inl ⟨_, rfl⟩
  | @car l n h =>
    have h := W_inv h n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact .inr ⟨_, _, _, rfl, h, hc.1.1.1⟩
  | @cdr l n h =>
    have h := W_inv h n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact .inr ⟨_, _, _, rfl, h, hc.1.1.2⟩

theorem WI_bounds {l n} (h : WI l n) : l.length ≤ 39 ∧ fine 2 l := by
  have hc := chk_all n h.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨h.2.2.1.trans hc.1.2, fine_mono l (by have := hc.2; omega) h.2.2.2.1⟩

theorem fine1b (b : Bool) {l} (h : fine 2 l) : fine 1 (b :: l) := by
  cases b with
  | true => exact fine_mono l (by omega) h
  | false => exact ⟨by omega, h⟩

theorem pass12 {l n b r} (h : WI l n) (hr : r < 9)
    (c1 : reach 60 (false, stt n, lbk n, b :: z8) (false, 35, b :: lbk n, z8) = true)
    (c2 : reach 60 (false, stt n, lbk n, b :: rp 8 true)
      (false, sk r, false :: b :: lbk n, rp 7 true) = true)
    (z : ℕ) (vs : List ℕ) (hv : r < vs.length) :
    Rp (A (b :: l) (rp (z + 8) false ++ true :: sR vs))
      (A (b :: l) (false :: (rp (z + 8) true ++ sM r vs))) := by
  have hf := (WI_bounds h).2
  obtain ⟨L, hl, r1⟩ := local_run h c1
  obtain ⟨L', hl', r2⟩ := local_run h c2
  have eL : L' = L := by rw [hl] at hl'; exact (List.append_cancel_left hl').symm
  subst eL
  have s1 : Rt (A (b :: l) (rp (z + 8) false ++ true :: sR vs))
      (C 35 (b :: l ++ [true]) (rp (z + 8) false ++ true :: sR vs)) := by
    have := r1 (rp z false ++ true :: sR vs)
    have e : rp (z + 8) false = z8 ++ rp z false := by
      rw [z8, rp, rp, List.replicate_append_replicate, Nat.add_comm]
    rw [A_cons, e]
    simpa [cf, hl] using this
  have s2 : Rp (C 35 (b :: l ++ [true]) (rp (z + 8) false ++ true :: sR vs))
      (A (b :: l) (rp (z + 9) true ++ sR vs)) := by
    refine .trans_right ((scanR (q := 35) (b := false) (w := true) (by decide +kernel) _ _ _).trans
      (goL (w := true) (q' := 1) (by decide +kernel) .refl)) ?_
    have := ret1 (rp (z + 8) true ++ b :: l) (true :: sR vs)
      (fine_fine1 _ (fine_ones _ _ (fine_mono _ (by omega) (fine1b b hf))))
    have e : A (rp (z + 8) true ++ b :: l) (true :: sR vs) = A (b :: l) (rp (z + 9) true ++ sR vs) := by
      simp only [A, List.reverse_append, rev_rp, List.append_assoc]
      rw [rp_comm]; rfl
    rw [e] at this
    simpa using this
  have s3 : Rt (A (b :: l) (rp (z + 9) true ++ sR vs))
      (C (sk r) (false :: b :: l ++ [true]) (rp (z + 8) true ++ sR vs)) := by
    have := r2 (rp (z + 1) true ++ sR vs)
    have e : rp (z + 9) true = rp 8 true ++ rp (z + 1) true := by
      rw [rp, rp, List.replicate_append_replicate]; congr 1; omega
    have e' : rp (z + 8) true = rp 7 true ++ rp (z + 1) true := by
      rw [rp, rp, List.replicate_append_replicate]; congr 1; omega
    rw [A_cons, e, e']
    simpa [cf, hl, List.append_assoc, -List.replicate_append_replicate] using this
  obtain ⟨s, hs, r4⟩ := mark r vs hr hv (rp (z + 8) true ++ (false :: b :: l ++ [true]))
  have hf2 : fine 0 (false :: b :: l) := ⟨by omega, fine1b b hf⟩
  have s5 : Rp (Z s (rp (z + 8) true ++ (false :: b :: l ++ [true])) (sM r vs))
      (A (rp (z + 8) true ++ false :: b :: l) (sM r vs)) := by
    rw [show rp (z + 8) true ++ (false :: b :: l ++ [true]) =
      (rp (z + 8) true ++ false :: b :: l) ++ [true] by simp]
    rcases hs with rfl | rfl
    · exact ret1 _ _ (fine_ones _ _ hf2)
    · exact ret _ 1 _ (by omega) (fine_ones _ _ hf2)
  have e6 : A (rp (z + 8) true ++ false :: b :: l) (sM r vs) =
      A (b :: l) (false :: (rp (z + 8) true ++ sM r vs)) := by
    simp [A, List.reverse_append]
  rw [e6] at s5
  exact .trans_right s1 (s2.trans (.trans_right
    (s3.trans ((scanR (sk_self r hr) _ _ _).trans r4)) s5))

theorem pass3 {l n b q} (h : WI l n) (hq : TR q true true q)
    (c3 : reach 60 (false, stt n, lbk n, b :: false :: rp 7 true)
      (false, q, false :: false :: b :: lbk n, rp 6 true) = true) (z : ℕ) (X : List Bool) :
    Rt (A (b :: l) (false :: (rp (z + 8) true ++ X)))
      (C q (rp (z + 7) true ++ false :: false :: b :: l ++ [true]) X) := by
  obtain ⟨L, hl, r1⟩ := local_run h c3
  have := r1 (rp (z + 1) true ++ X)
  have e : rp (z + 8) true = rp 7 true ++ rp (z + 1) true := by
    rw [rp, rp, List.replicate_append_replicate]; congr 1; omega
  have e' : rp (z + 7) true = rp 6 true ++ rp (z + 1) true := by
    rw [rp, rp, List.replicate_append_replicate]; congr 1; omega
  have s1 : Rt (A (b :: l) (false :: (rp (z + 8) true ++ X)))
      (C q (false :: false :: b :: l ++ [true]) (rp (z + 7) true ++ X)) := by
    rw [A_cons, e, e']
    simpa [cf, hl, List.append_assoc, -List.replicate_append_replicate] using this
  simpa using s1.trans (scanR hq _ _ _)

theorem sR_head {vs : List ℕ} (h : vs ≠ []) : ∃ R, sR vs = false :: R := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs => exact ⟨_, rfl⟩

/-- from state 40 over the ones of the gap to the incremented path -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1126-L1137 (via LTS Wiki)
theorem finish (p : List Bool) (hf : fine 0 p) (k : ℕ) {vs : List ℕ} (h : vs ≠ []) :
    ∃ z, k + 2 ≤ z ∧ Rp (Z 40 (rp (k + 1) true ++ false :: false :: p ++ [true]) (sR vs))
      (A (incr p) (rp z false ++ true :: sR vs)) := by
  obtain ⟨R, hR⟩ := sR_head h
  obtain ⟨z, hz, h1⟩ := inc4 p 2 k R hf
  refine ⟨z, by omega, ?_⟩
  rw [hR]
  refine .trans_right ?_ h1
  have := back40 k (false :: p ++ [true]) (false :: R)
  refine Relation.ReflTransGen.trans (by simpa using this) ?_
  refine goL (w := false) (q' := 4) (by decide +kernel) ?_
  exact .refl

structure S where
  (np tw ws ac p1 p2 s1 s2 pl : ℕ)

def S.get (m : S) : ℕ → ℕ
  | 0 => m.np | 1 => m.tw | 2 => m.ws | 3 => m.ac | 4 => m.p1 | 5 => m.p2
  | 6 => m.s1 | 7 => m.s2 | 8 => m.pl | _ => 0
def S.inc (m : S) : ℕ → S
  | 0 => { m with np := m.np + 1 } | 1 => { m with tw := m.tw + 1 } | 2 => { m with ws := m.ws + 1 }
  | 3 => { m with ac := m.ac + 1 } | 4 => { m with p1 := m.p1 + 1 } | 5 => { m with p2 := m.p2 + 1 }
  | 6 => { m with s1 := m.s1 + 1 } | 7 => { m with s2 := m.s2 + 1 } | 8 => { m with pl := m.pl + 1 }
  | _ => m
def S.dec (m : S) : ℕ → S
  | 0 => { m with np := m.np - 1 } | 1 => { m with tw := m.tw - 1 } | 2 => { m with ws := m.ws - 1 }
  | 3 => { m with ac := m.ac - 1 } | 4 => { m with p1 := m.p1 - 1 } | 5 => { m with p2 := m.p2 - 1 }
  | 6 => { m with s1 := m.s1 - 1 } | 7 => { m with s2 := m.s2 - 1 } | 8 => { m with pl := m.pl - 1 }
  | _ => m
def vr (m : S) : List ℕ := [m.ws, m.pl, m.tw, m.p1, m.ac, m.s2, m.np, m.p2, m.s1]

theorem vr_inc (m : S) (e : List ℕ) : ∀ r < 9, incL (phys r) (vr m ++ e) = vr (m.inc r) ++ e := by
  intro r hr; interval_cases r <;> rfl
theorem vr_dec (m : S) (e : List ℕ) : ∀ r < 9, decL (phys r) (vr m ++ e) = vr (m.dec r) ++ e := by
  intro r hr; interval_cases r <;> rfl
theorem vr_get (m : S) (e : List ℕ) : ∀ r < 9, (vr m ++ e).getD (phys r) 0 = m.get r := by
  intro r hr; interval_cases r <;> rfl
theorem phys_lt : ∀ r < 9, phys r < 9 := by decide

/-- machine configurations that represent path `p` and registers `m` -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1166-L1167 (via LTS Wiki)
def St (p : List Bool) (m : S) (c : Cn) : Prop :=
  ∃ z e, 64 ≤ p.length + z ∧ e ≠ [] ∧ c = A p (rp z false ++ true :: sR (vr m ++ e))

inductive X | n | b (k : ℕ) | c (k : ℕ)
def ex : X → List Bool → List Bool
  | .n, p => incr p
  | .b k, p => incr (strip false k p)
  | .c k, p => strip true k p

def Sem (e : E) (m : S) (x : X) (m' : S) : Prop :=
  ∀ p, W p e → ∀ c, St p m c → ∃ c', Rp c c' ∧ St (ex x p) m' c'

theorem sem_I (r : ℕ) (m : S) : Sem (.I r) m .n (m.inc r) := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hr, c1⟩, c2⟩, c3⟩ := hc
  obtain ⟨hb, hf⟩ := WI_bounds h
  obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
  have hlen : phys r < (vr m ++ e).length := by
    have := phys_lt r hr; simp [vr]; omega
  have r1 := pass12 h (phys_lt r hr) c1 c2 z _ hlen
  have r2 := pass3 h (by decide +kernel) c3 z (sM (phys r) (vr m ++ e))
  have r3 := boxI (phys r) (vr m ++ e) hlen (rp (z + 7) true ++ false :: false :: b :: l ++ [true])
  rw [vr_inc m e r hr] at r3
  obtain ⟨z', hz', r4⟩ := finish (b :: l) (fine_mono _ (by omega) (fine1b b hf)) (z + 6)
    (vs := vr (m.inc r) ++ e ++ [1]) (by simp)
  refine ⟨_, r1.trans (.trans_right (r2.trans r3) r4), z', e ++ [1], ?_, by simp, ?_⟩
  · simp only [ex, incr_length]; omega
  · simp [ex]

theorem sem_D (r : ℕ) (m : S) (h0 : m.get r ≠ 0) : Sem (.D r) m .n (m.dec r) := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hr, -⟩, c1⟩, c2⟩, c3⟩ := hc
  obtain ⟨hb, hf⟩ := WI_bounds h
  obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
  have hlen : phys r < (vr m ++ e).length := by
    have := phys_lt r hr; simp [vr]; omega
  have r1 := pass12 h (phys_lt r hr) c1 c2 z _ hlen
  have r2 := pass3 h (by decide +kernel) c3 z (sM (phys r) (vr m ++ e))
  have r3 := boxP (phys r) (vr m ++ e) hlen (by rwa [vr_get m e r hr])
    (rp (z + 7) true ++ false :: false :: b :: l ++ [true])
  rw [vr_dec m e r hr] at r3
  obtain ⟨z', hz', r4⟩ := finish (b :: l) (fine_mono _ (by omega) (fine1b b hf)) (z + 7)
    (vs := vr (m.dec r) ++ e) (by simp [vr])
  refine ⟨_, r1.trans (.trans_right (r2.trans r3) r4), z', e, ?_, he, ?_⟩
  · simp only [ex, incr_length]; omega
  · simp [ex]

theorem sem_D0 (r : ℕ) (m : S) (h0 : m.get r = 0) : Sem (.D r) m (.b 1) m := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hr, hb'⟩, c1⟩, c2⟩, c3⟩ := hc
  have : b = false := by simpa using hb'
  subst this
  obtain ⟨hb, hf⟩ := WI_bounds h
  obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
  have hel : 0 < e.length := List.length_pos_iff.mpr he
  have hlen : phys r + 1 < (vr m ++ e).length := by
    have := phys_lt r hr; simp [vr]; omega
  have r1 := pass12 h (phys_lt r hr) c1 c2 z (vr m ++ e) (by omega)
  have r2 := pass3 h (by decide +kernel) c3 z (sM (phys r) (vr m ++ e))
  have r3 := boxZ (phys r) (vr m ++ e) hlen (by rwa [vr_get m e r hr])
    (rp (z + 7) true ++ false :: false :: false :: l ++ [true])
  obtain ⟨R, hR⟩ := sR_head (vs := vr m ++ e) (by simp [vr])
  obtain ⟨z', hz', r4⟩ := inc4 l 2 (z + 7) R (fine_mono _ (by omega) hf)
  have r5 : Rt (Z 97 (rp (z + 7) true ++ false :: false :: false :: l ++ [true]) (sR (vr m ++ e)))
      (Z 4 (l ++ [true]) (rp 2 false ++ (rp (z + 7 + 1) true ++ false :: R))) := by
    rw [← hR]
    have := scanL (q := 97) (b := true) (w := true) (by decide +kernel) (z + 7)
      (false :: false :: false :: l ++ [true]) (sR (vr m ++ e))
    refine Relation.ReflTransGen.trans (by simpa using this) ?_
    refine goL (w := true) (q' := 113) (by decide +kernel) ?_
    refine goL (w := false) (q' := 40) (by decide +kernel) ?_
    exact goL (w := false) (q' := 4) (by decide +kernel) .refl
  refine ⟨_, r1.trans (.trans_right (r2.trans (r3.trans r5)) r4), z', e, ?_, he, ?_⟩
  · simp only [ex, strip, incr_length]; simp at hz ⊢; omega
  · simp [ex, strip, hR]

theorem sem_B (k : ℕ) (m : S) : Sem (.B k) m (.b k) m := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk] at hc
  split at hc
  · rename_i s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨hb, hf⟩ := WI_bounds h
    obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
    obtain ⟨L, hl, r1⟩ := local_run h c1
    have hst : strip false k (b :: l) = s ++ L := by rw [hl]; exact sw_strip _ _ _ _ _ hs
    obtain ⟨R, hR⟩ := sR_head (vs := vr m ++ e) (by simp [vr])
    have hfs : fine 0 (s ++ L) := by
      have hsuf : ∀ (l : List Bool) (k : ℕ), ∃ a, l = a ++ strip false k l := by
        intro l
        induction l with
        | nil => intro k; exact ⟨[], by cases k <;> rfl⟩
        | cons x l ih =>
          intro k
          cases k with
          | zero => exact ⟨[], rfl⟩
          | succ k =>
            simp only [strip]; split
            · obtain ⟨a, ha⟩ := ih k; exact ⟨x :: a, by rw [List.cons_append, ← ha]⟩
            · obtain ⟨a, ha⟩ := ih (k + 1); exact ⟨x :: a, by rw [List.cons_append, ← ha]⟩
      obtain ⟨a, ha⟩ := hsuf (b :: l) k
      rw [← hst]
      refine fine_app a _ (k := 1) ?_
      rw [← ha]; exact fine1b b hf
    obtain ⟨z', hz', r4⟩ := inc4 (s ++ L) (9 + (lbk n).length - s.length + z) 0 R hfs
    have r2 := r1 (rp z false ++ true :: sR (vr m ++ e))
    refine ⟨_, .trans_right ?_ r4, z', e, ?_, he, ?_⟩
    · have e1 : rp (z + 8) false = z8 ++ rp z false := by
        rw [z8, rp, rp, List.replicate_append_replicate, Nat.add_comm]
      have e2 : rp (9 + (lbk n).length - s.length + z) false =
        rp (9 + (lbk n).length - s.length) false ++ rp z false := by
          rw [rp, rp, List.replicate_append_replicate]
      rw [A_cons, e1, e2, ← hR]
      simpa [cf, -List.replicate_append_replicate] using r2
    · simp only [ex, incr_length, hst]
      have := congrArg List.length hl
      simp at this hz ⊢; omega
    · simp only [ex, hst, hR]
  · simp at hc

theorem sem_K (k : ℕ) (m : S) : Sem (.K k) m (.c k) m := by
  rintro p hW c ⟨z, e, hz, he, rfl⟩
  obtain ⟨n, hn⟩ | ⟨b, l, n, rfl, h, hc⟩ := W_leaf hW
  · simp at hn
  simp only [chk] at hc
  split at hc
  · rename_i s hs
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨i, -, c1, c2⟩ := hc
    obtain ⟨hb, hf⟩ := WI_bounds h
    obtain ⟨z, rfl⟩ : ∃ y, z = y + 8 := ⟨z - 8, by simp at hz; omega⟩
    obtain ⟨L, hl, r1⟩ := local_run h c1
    have hst : strip true k (b :: l) = s ++ L := by rw [hl]; exact sw_strip _ _ _ _ _ hs
    have hfs : fine 0 (s ++ L) := by
      have hsuf : ∀ (l : List Bool) (k : ℕ), ∃ a, l = a ++ strip true k l := by
        intro l
        induction l with
        | nil => intro k; exact ⟨[], by cases k <;> rfl⟩
        | cons x l ih =>
          intro k
          cases k with
          | zero => exact ⟨[], rfl⟩
          | succ k =>
            simp only [strip]; split
            · obtain ⟨a, ha⟩ := ih k; exact ⟨x :: a, by rw [List.cons_append, ← ha]⟩
            · obtain ⟨a, ha⟩ := ih (k + 1); exact ⟨x :: a, by rw [List.cons_append, ← ha]⟩
      obtain ⟨a, ha⟩ := hsuf (b :: l) k
      rw [← hst]
      refine fine_app a _ (k := 1) ?_
      rw [← ha]; exact fine1b b hf
    have r2 := r1 (rp z false ++ true :: sR (vr m ++ e))
    have r3 := ret1 (rp i false ++ (s ++ L))
      (rp (9 + (lbk n).length - s.length - i) false ++ (rp z false ++ true :: sR (vr m ++ e)))
      (fine1_zeros _ _ (fine_fine1 _ hfs))
    refine ⟨_, .trans_right ?_ r3, 9 + (lbk n).length - s.length + z, e, ?_, he, ?_⟩
    · have e1 : rp (z + 8) false = z8 ++ rp z false := by
        rw [z8, rp, rp, List.replicate_append_replicate, Nat.add_comm]
      rw [A_cons, e1]
      simpa [cf, -List.replicate_append_replicate] using r2
    · simp only [ex, hst]
      have := congrArg List.length hl
      simp at this hz ⊢; omega
    · simp only [ex, hst]
      have e3 : rp (9 + (lbk n).length - s.length + z) false =
          rp i false ++ (rp (9 + (lbk n).length - s.length - i) false ++ rp z false) := by
        rw [rp, rp, rp, List.replicate_append_replicate, List.replicate_append_replicate]
        congr 1; omega
      rw [e3]
      simp [A, List.reverse_append, -List.replicate_append_replicate]
  · simp at hc

end K230
end T3

section T4
namespace K230
open Relation

theorem St_car {p n m c} (h : W p (.N n)) : St p m c → St (false :: p) m c := by
  rintro ⟨z, e, hz, he, rfl⟩
  have := (WI_bounds (W_inv h n rfl)).1
  obtain ⟨z, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
  exact ⟨z, e, by simp; omega, he, by simp [A, List.replicate_succ]⟩
theorem St_zero {p m c} : St (false :: p) m c → St p m c := by
  rintro ⟨z, e, hz, he, rfl⟩
  exact ⟨z + 1, e, by simp at hz; omega, he, by simp [A, List.replicate_succ]⟩

section rules
variable {n : ℕ} {a b : E} {m m1 m2 m3 : S}

theorem car_b1 (ha : (nd n).1 = a) (h : Sem a m (.b 1) m1) : Sem (.N n) m .n m1 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  exact ⟨c', h1, by simpa [ex, strip] using h2⟩
theorem car_b (k : ℕ) (ha : (nd n).1 = a) (h : Sem a m (.b (k + 2)) m1) : Sem (.N n) m (.b (k + 1)) m1 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  exact ⟨c', h1, by simpa [ex, strip] using h2⟩
theorem car_c (k : ℕ) (ha : (nd n).1 = a) (h : Sem a m (.c (k + 1)) m1) : Sem (.N n) m (.c (k + 1)) m1 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  exact ⟨c', h1, by simpa [ex, strip] using h2⟩
theorem cdr_n (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1) (k : Sem b m1 .n m2) :
    Sem (.N n) m .n m2 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  obtain ⟨c'', h3, h4⟩ := k _ (hb ▸ hW.cdr) c' h2
  exact ⟨c'', h1.trans h3, St_zero h4⟩
theorem cdr_b (j : ℕ) (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1)
    (k : Sem b m1 (.b (j + 1)) m2) : Sem (.N n) m (.b (j + 1)) m2 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  obtain ⟨c'', h3, h4⟩ := k _ (hb ▸ hW.cdr) c' h2
  exact ⟨c'', h1.trans h3, by simpa [ex, strip, incr] using h4⟩
theorem cdr_c (j : ℕ) (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1)
    (k : Sem b m1 (.c (j + 2)) m2) : Sem (.N n) m (.c (j + 1)) m2 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  obtain ⟨c'', h3, h4⟩ := k _ (hb ▸ hW.cdr) c' h2
  exact ⟨c'', h1.trans h3, by simpa [ex, strip, incr] using h4⟩
theorem cdr_l {x} (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1)
    (k : Sem b m1 (.c 1) m2) (l : Sem (.N n) m2 x m3) : Sem (.N n) m x m3 := by
  intro p hW c hc
  obtain ⟨c', h1, h2⟩ := h _ (ha ▸ hW.car) c (St_car hW hc)
  obtain ⟨c'', h3, h4⟩ := k _ (hb ▸ hW.cdr) c' h2
  obtain ⟨c3, h5, h6⟩ := l _ hW c'' (by simpa [ex, strip, incr] using h4)
  exact ⟨c3, h1.trans (h3.trans h5), h6⟩
end rules

theorem loop {n r : ℕ} {b : E} (ha : (nd n).1 = .D r) (hb : (nd n).2 = b) (g Q : S → S)
    (hg : ∀ m : S, Sem b m (.c 1) (g m)) (hr : ∀ m : S, (g (m.dec r)).get r = m.get r - 1)
    (h0 : ∀ m : S, m.get r = 0 → Q m = m) (hS : ∀ m : S, m.get r ≠ 0 → Q (g (m.dec r)) = Q m) :
    ∀ m : S, Sem (.N n) m .n (Q m) := by
  have key : ∀ (k : ℕ) (m : S), m.get r = k → Sem (.N n) m .n (Q m) := by
    intro k
    induction k with
    | zero => intro m hm; rw [h0 m hm]; exact car_b1 ha (sem_D0 r m hm)
    | succ k ih =>
      intro m hm
      have := ih (g (m.dec r)) (by rw [hr, hm]; rfl)
      rw [hS m (by omega)] at this
      exact cdr_l ha hb (sem_D r m (by omega)) (hg _) this
  exact fun m => key _ m rfl

theorem b1 (m : S) : Sem (.N 1) m (.c 2) (m.inc 6) := cdr_c 1 (show (nd 1).1 = _ from rfl) (show (nd 1).2 = _ from rfl) (sem_I 6 _) (sem_K 3 _)
theorem b9 (m : S) : Sem (.N 9) m (.c 1) (m.inc 6) := cdr_c 0 (show (nd 9).1 = _ from rfl) (show (nd 9).2 = _ from rfl) (sem_I 6 _) (sem_K 2 _)
theorem b15 (m : S) : Sem (.N 15) m (.c 1) (m.inc 8) := cdr_c 0 (show (nd 15).1 = _ from rfl) (show (nd 15).2 = _ from rfl) (sem_I 8 _) (sem_K 2 _)
theorem b18 (m : S) : Sem (.N 18) m (.c 1) (m.inc 3) := cdr_c 0 (show (nd 18).1 = _ from rfl) (show (nd 18).2 = _ from rfl) (sem_I 3 _) (sem_K 2 _)
theorem b21 (m : S) : Sem (.N 21) m (.c 1) (m.inc 4) := cdr_c 0 (show (nd 21).1 = _ from rfl) (show (nd 21).2 = _ from rfl) (sem_I 4 _) (sem_K 2 _)
theorem b25 (m : S) : Sem (.N 25) m (.c 1) (m.inc 1) := cdr_c 0 (show (nd 25).1 = _ from rfl) (show (nd 25).2 = _ from rfl) (sem_I 1 _) (sem_K 2 _)
theorem b34 (m : S) : Sem (.N 34) m (.c 1) (m.inc 2) := cdr_c 0 (show (nd 34).1 = _ from rfl) (show (nd 34).2 = _ from rfl) (sem_I 2 _) (sem_K 2 _)
theorem b43 (m : S) : Sem (.N 43) m (.c 1) (m.inc 5) := cdr_c 0 (show (nd 43).1 = _ from rfl) (show (nd 43).2 = _ from rfl) (sem_I 5 _) (sem_K 2 _)
theorem b39 (m : S) : Sem (.N 39) m (.c 1) ((m.inc 1).inc 6) := cdr_c 0 (show (nd 39).1 = _ from rfl) (show (nd 39).2 = _ from rfl) (sem_I 1 _) (b1 _)
theorem b2 (m : S) : Sem (.N 2) m (.c 1) ((m.inc 8).inc 6) := cdr_c 0 (show (nd 2).1 = _ from rfl) (show (nd 2).2 = _ from rfl) (sem_I 8 _) (b1 _)
theorem b27 (m : S) : Sem (.N 27) m (.c 1) ((m.inc 7).inc 6) := cdr_c 0 (show (nd 27).1 = _ from rfl) (show (nd 27).2 = _ from rfl) (sem_I 7 _) (b1 _)
theorem n51 (m : S) : Sem (.N 51) m .n ((m.inc 1).inc 1) := cdr_n (show (nd 51).1 = _ from rfl) (show (nd 51).2 = _ from rfl) (sem_I 1 _) (sem_I 1 _)
theorem n52 (m : S) : Sem (.N 52) m .n ((((m.inc 1).inc 1).inc 1).inc 1) := cdr_n (show (nd 52).1 = _ from rfl) (show (nd 52).2 = _ from rfl) (n51 _) (n51 _)
theorem b53 (m : S) : Sem (.N 53) m (.c 1) ((((m.inc 1).inc 1).inc 1).inc 1) := cdr_c 0 (show (nd 53).1 = _ from rfl) (show (nd 53).2 = _ from rfl) (n52 _) (sem_K 2 _)
theorem n3 (m : S) : Sem (.N 3) m .n { m with pl := m.pl + m.np, s1 := m.s1 + m.np, np := 0 } :=
  loop (show (nd 3).1 = _ from rfl) (show (nd 3).2 = _ from rfl) (fun m => (m.inc 8).inc 6) (fun m => { m with pl := m.pl + m.np, s1 := m.s1 + m.np, np := 0 }) b2
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n10 (m : S) : Sem (.N 10) m .n { m with s1 := m.s1 + m.s2, s2 := 0 } :=
  loop (show (nd 10).1 = _ from rfl) (show (nd 10).2 = _ from rfl) (fun m => m.inc 6) (fun m => { m with s1 := m.s1 + m.s2, s2 := 0 }) b9
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n16 (m : S) : Sem (.N 16) m .n { m with pl := m.pl + m.s2, s2 := 0 } :=
  loop (show (nd 16).1 = _ from rfl) (show (nd 16).2 = _ from rfl) (fun m => m.inc 8) (fun m => { m with pl := m.pl + m.s2, s2 := 0 }) b15
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n19 (m : S) : Sem (.N 19) m .n { m with ac := m.ac + m.s1, s1 := 0 } :=
  loop (show (nd 19).1 = _ from rfl) (show (nd 19).2 = _ from rfl) (fun m => m.inc 3) (fun m => { m with ac := m.ac + m.s1, s1 := 0 }) b18
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n22 (m : S) : Sem (.N 22) m .n { m with p1 := m.p1 + m.s1, s1 := 0 } :=
  loop (show (nd 22).1 = _ from rfl) (show (nd 22).2 = _ from rfl) (fun m => m.inc 4) (fun m => { m with p1 := m.p1 + m.s1, s1 := 0 }) b21
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n24 (m : S) : Sem (.N 24) m .n { m with s1 := m.s1 + m.tw, tw := 0 } :=
  loop (show (nd 24).1 = _ from rfl) (show (nd 24).2 = _ from rfl) (fun m => m.inc 6) (fun m => { m with s1 := m.s1 + m.tw, tw := 0 }) b9
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n26 (m : S) : Sem (.N 26) m .n { m with tw := m.tw + m.ws, ws := 0 } :=
  loop (show (nd 26).1 = _ from rfl) (show (nd 26).2 = _ from rfl) (fun m => m.inc 1) (fun m => { m with tw := m.tw + m.ws, ws := 0 }) b25
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n28 (m : S) : Sem (.N 28) m .n { m with s2 := m.s2 + m.tw, s1 := m.s1 + m.tw, tw := 0 } :=
  loop (show (nd 28).1 = _ from rfl) (show (nd 28).2 = _ from rfl) (fun m => (m.inc 7).inc 6) (fun m => { m with s2 := m.s2 + m.tw, s1 := m.s1 + m.tw, tw := 0 }) b27
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n29 (m : S) : Sem (.N 29) m .n { m with tw := m.tw + m.s1, s1 := 0 } :=
  loop (show (nd 29).1 = _ from rfl) (show (nd 29).2 = _ from rfl) (fun m => m.inc 1) (fun m => { m with tw := m.tw + m.s1, s1 := 0 }) b25
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n35 (m : S) : Sem (.N 35) m .n { m with ws := m.ws + m.s2, s2 := 0 } :=
  loop (show (nd 35).1 = _ from rfl) (show (nd 35).2 = _ from rfl) (fun m => m.inc 2) (fun m => { m with ws := m.ws + m.s2, s2 := 0 }) b34
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n40 (m : S) : Sem (.N 40) m .n { m with tw := m.tw + m.p1, s1 := m.s1 + m.p1, p1 := 0 } :=
  loop (show (nd 40).1 = _ from rfl) (show (nd 40).2 = _ from rfl) (fun m => (m.inc 1).inc 6) (fun m => { m with tw := m.tw + m.p1, s1 := m.s1 + m.p1, p1 := 0 }) b39
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n42 (m : S) : Sem (.N 42) m .n { m with tw := m.tw + m.p2, s1 := m.s1 + m.p2, p2 := 0 } :=
  loop (show (nd 42).1 = _ from rfl) (show (nd 42).2 = _ from rfl) (fun m => (m.inc 1).inc 6) (fun m => { m with tw := m.tw + m.p2, s1 := m.s1 + m.p2, p2 := 0 }) b39
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n44 (m : S) : Sem (.N 44) m .n { m with p2 := m.p2 + m.s1, s1 := 0 } :=
  loop (show (nd 44).1 = _ from rfl) (show (nd 44).2 = _ from rfl) (fun m => m.inc 5) (fun m => { m with p2 := m.p2 + m.s1, s1 := 0 }) b43
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n60 (m : S) : Sem (.N 60) m .n { m with tw := m.tw + m.ac, s1 := m.s1 + m.ac, ac := 0 } :=
  loop (show (nd 60).1 = _ from rfl) (show (nd 60).2 = _ from rfl) (fun m => (m.inc 1).inc 6) (fun m => { m with tw := m.tw + m.ac, s1 := m.s1 + m.ac, ac := 0 }) b39
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n145 (m : S) : Sem (.N 145) m .n { m with s2 := m.s2 + m.ac, s1 := m.s1 + m.ac, ac := 0 } :=
  loop (show (nd 145).1 = _ from rfl) (show (nd 145).2 = _ from rfl) (fun m => (m.inc 7).inc 6) (fun m => { m with s2 := m.s2 + m.ac, s1 := m.s1 + m.ac, ac := 0 }) b27
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n160 (m : S) : Sem (.N 160) m .n { m with p2 := m.p2 + m.p1, p1 := 0 } :=
  loop (show (nd 160).1 = _ from rfl) (show (nd 160).2 = _ from rfl) (fun m => m.inc 5) (fun m => { m with p2 := m.p2 + m.p1, p1 := 0 }) b43
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m
theorem n158 (m : S) : Sem (.N 158) m .n { m with tw := 0 } :=
  loop (show (nd 158).1 = _ from rfl) (show (nd 158).2 = _ from rfl) (fun m => m) (fun m => { m with tw := 0 }) (fun m => sem_K 1 m)
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.dec]; try omega) m
theorem n154 (m : S) : Sem (.N 154) m .n { m with p2 := 0 } :=
  loop (show (nd 154).1 = _ from rfl) (show (nd 154).2 = _ from rfl) (fun m => m) (fun m => { m with p2 := 0 }) (fun m => sem_K 1 m)
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.dec]; try omega) m
theorem n54 (m : S) : Sem (.N 54) m .n { m with tw := m.tw + 4 * m.s2, s2 := 0 } :=
  loop (show (nd 54).1 = _ from rfl) (show (nd 54).2 = _ from rfl) (fun m => (((m.inc 1).inc 1).inc 1).inc 1) (fun m => { m with tw := m.tw + 4 * m.s2, s2 := 0 }) b53
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by rintro ⟨⟩ h; simp [S.get] at h; simp [S.inc, S.dec]; try omega) m

end K230
end T4

section T5
namespace K230
open Relation

/- pairing -/
def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 1 + tri n
def P (a b : ℕ) : ℕ := tri (a + b) + b
def uS : ℕ × ℕ → ℕ × ℕ
  | (a + 1, b) => (a, b + 1)
  | (0, b) => (b + 1, 0)
def unP (z : ℕ) : ℕ × ℕ := uS^[z] (0, 0)

theorem P_uS (x : ℕ × ℕ) : P (uS x).1 (uS x).2 = P x.1 x.2 + 1 := by
  rcases x with ⟨_ | a, b⟩
  · simp [uS, P, tri]; omega
  · simp only [uS, P]; rw [show a + (b + 1) = a + 1 + b by omega]; omega
theorem unP_succ (z : ℕ) : unP (z + 1) = uS (unP z) := Function.iterate_succ_apply' _ _ _
theorem P_unP (z : ℕ) : P (unP z).1 (unP z).2 = z := by
  induction z with
  | zero => rfl
  | succ z ih => rw [unP_succ, P_uS, ih]
theorem uS_pred (a b : ℕ) (h : P a b ≠ 0) : ∃ x, uS x = (a, b) := by
  cases b with
  | succ b => exact ⟨(a + 1, b), rfl⟩
  | zero => cases a with
    | zero => simp [P, tri] at h
    | succ a => exact ⟨(0, a), rfl⟩
theorem unP_P : ∀ (n a b : ℕ), P a b = n → unP n = (a, b) := by
  intro n
  induction n with
  | zero =>
    intro a b h
    have hb : b = 0 := by unfold P at h; omega
    subst hb
    cases a with
    | zero => rfl
    | succ a => simp [P, tri] at h
  | succ n ih =>
    intro a b h
    obtain ⟨x, hx⟩ := uS_pred a b (by omega)
    have h1 := P_uS x
    rw [hx] at h1
    rw [unP_succ, ih x.1 x.2 (by simp only at h1; omega), hx]
theorem unP_P' (a b : ℕ) : unP (P a b) = (a, b) := unP_P _ _ _ rfl

/- unpairing loops -/
theorem n8z (m : S) (h : m.s1 = 0) : Sem (.N 8) m .n m := car_b1 (show (nd 8).1 = _ from rfl) (sem_D0 6 m h)
theorem n8s (m : S) (h : m.s1 ≠ 0) : Sem (.N 8) m (.b 1) (m.dec 6) :=
  cdr_b 0 (show (nd 8).1 = _ from rfl) (show (nd 8).2 = _ from rfl) (sem_D 6 m h) (sem_B 1 _)
def uu (m : S) : S := { m with s1 := (uS (m.s1, m.s2)).1, s2 := (uS (m.s1, m.s2)).2 }
theorem n11 (m : S) : Sem (.N 11) (m.inc 7) .n (uu m) := by
  rcases m with ⟨a0, a1, a2, a3, a4, a5, _ | a6, a7, a8⟩
  · have h1 := n10 ((⟨a0, a1, a2, a3, a4, a5, 0, a7, a8⟩ : S).inc 7)
    have h2 := cdr_n (show (nd 11).1 = _ from rfl) (show (nd 11).2 = _ from rfl) (n8z ((⟨a0, a1, a2, a3, a4, a5, 0, a7, a8⟩ : S).inc 7) rfl) h1
    simpa [uu, uS, S.inc] using h2
  · exact car_b1 (show (nd 11).1 = _ from rfl) (n8s _ (by simp [S.inc]))
theorem b13 (m : S) : Sem (.N 13) m (.c 1) (uu m) :=
  cdr_c 0 (show (nd 13).1 = _ from rfl) (show (nd 13).2 = _ from rfl) (sem_I 7 m) (cdr_c 1 (show (nd 12).1 = _ from rfl) (show (nd 12).2 = _ from rfl) (n11 m) (sem_K 3 _))
theorem n14 (m : S) : Sem (.N 14) m .n { m with
    pl := 0, s1 := (uS^[m.pl] (m.s1, m.s2)).1, s2 := (uS^[m.pl] (m.s1, m.s2)).2 } :=
  loop (show (nd 14).1 = _ from rfl) (show (nd 14).2 = _ from rfl) uu (fun m => { m with
    pl := 0, s1 := (uS^[m.pl] (m.s1, m.s2)).1, s2 := (uS^[m.pl] (m.s1, m.s2)).2 }) b13
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by
      rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, _ | a8⟩ h
      · simp [S.get] at h
      · simp [S.dec, uu, Function.iterate_succ_apply]) m
theorem n49 (m : S) : Sem (.N 49) m .n { m with
    ws := 0, s1 := (uS^[m.ws] (m.s1, m.s2)).1, s2 := (uS^[m.ws] (m.s1, m.s2)).2 } :=
  loop (show (nd 49).1 = _ from rfl) (show (nd 49).2 = _ from rfl) uu (fun m => { m with
    ws := 0, s1 := (uS^[m.ws] (m.s1, m.s2)).1, s2 := (uS^[m.ws] (m.s1, m.s2)).2 }) b13
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by
      rintro ⟨a0, a1, _ | a2, a3, a4, a5, a6, a7, a8⟩ h
      · simp [S.get] at h
      · simp [S.dec, uu, Function.iterate_succ_apply]) m

/- the pairing loop -/
theorem n33 : ∀ (k : ℕ) (m : S), m.s1 + m.tw = k →
    Sem (.N 33) m .n { m with tw := 0, s1 := 0, s2 := m.s2 + P m.s1 m.tw } := by
  intro k
  induction k with
  | zero =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    have h1 : a6 = 0 := by simp at h; omega
    have h2 : a1 = 0 := by simp at h; omega
    subst h1; subst h2
    have h3 := n28 ⟨a0, 0, a2, a3, a4, a5, 0, a7, a8⟩
    have h4 := cdr_n (show (nd 33).1 = _ from rfl) (show (nd 33).2 = _ from rfl) h3 (car_b1 (show (nd 32).1 = _ from rfl) (sem_D0 6 _ rfl))
    simpa [P, tri] using h4
  | succ k ih =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h
    have h3 := n28 ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
    have h5 := ih ⟨a0, k, a2, a3, a4, a5, 0, a7 + a1 + 1, a8⟩ (by simp)
    simp only [h] at h3
    have h4 : Sem (.N 32) ⟨a0, 0, a2, a3, a4, a5, k + 1, a7 + a1, a8⟩ (.c 1)
        ⟨a0, k, a2, a3, a4, a5, 0, a7 + a1 + 1, a8⟩ := by
      refine cdr_c 0 (show (nd 32).1 = _ from rfl) (show (nd 32).2 = _ from rfl) (sem_D 6 _ (by simp [S.get])) ?_
      refine cdr_c 1 (show (nd 31).1 = _ from rfl) (show (nd 31).2 = _ from rfl) (cdr_n (show (nd 30).1 = _ from rfl) (show (nd 30).2 = _ from rfl) (sem_I 7 _) ?_) (sem_K 3 _)
      show Sem (.N 29) _ .n _
      have := n29 (((⟨a0, 0, a2, a3, a4, a5, k + 1, a7 + a1, a8⟩ : S).dec 6).inc 7)
      simpa [S.dec, S.inc] using this
    have h6 := cdr_l (show (nd 33).1 = _ from rfl) (show (nd 33).2 = _ from rfl) h3 h4 h5
    have e : a7 + a1 + 1 + P 0 k = a7 + P a6 a1 := by
      unfold P; rw [h, Nat.zero_add]; simp only [tri]; omega
    simp only [e] at h6
    exact h6

/- the equality test -/
theorem n153 : ∀ (k : ℕ) (m : S), m.s1 = k → Sem (.N 153) m .n
    { m with s1 := 0, p2 := if k ≤ m.p2 then m.p2 - k else k - m.p2 } := by
  intro k
  induction k with
  | zero =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h; subst h
    have := car_b1 (n := 153) (show (nd 153).1 = _ from rfl) (sem_D0 6 ⟨a0, a1, a2, a3, a4, a5, 0, a7, a8⟩ rfl)
    simpa using this
  | succ k ih =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h; subst h
    have h1 := sem_D 6 ⟨a0, a1, a2, a3, a4, a5, k + 1, a7, a8⟩ (by simp [S.get])
    cases a5 with
    | zero =>
      have h2 : Sem (.N 152) ⟨a0, a1, a2, a3, a4, 0, k, a7, a8⟩ .n
          ⟨a0, a1, a2, a3, a4, k + 1, 0, a7, a8⟩ := by
        refine cdr_n (show (nd 152).1 = _ from rfl) (show (nd 152).2 = _ from rfl) (car_b1 (show (nd 150).1 = _ from rfl) (sem_D0 5 _ rfl)) ?_
        refine cdr_n (show (nd 151).1 = _ from rfl) (show (nd 151).2 = _ from rfl) (n44 _) ?_
        show Sem (.I 5) _ .n _
        have := sem_I 5 ⟨a0, a1, a2, a3, a4, 0 + k, 0, a7, a8⟩
        simpa [S.inc] using this
      have := cdr_n (show (nd 153).1 = _ from rfl) (show (nd 153).2 = _ from rfl) h1 h2
      simpa using this
    | succ a5 =>
      have h2 : Sem (.N 152) ⟨a0, a1, a2, a3, a4, a5 + 1, k, a7, a8⟩ (.c 1)
          ⟨a0, a1, a2, a3, a4, a5, k, a7, a8⟩ :=
        car_c 0 (show (nd 152).1 = _ from rfl) (cdr_c 0 (show (nd 150).1 = _ from rfl) (show (nd 150).2 = _ from rfl) (sem_D 5 _ (by simp [S.get])) (sem_K 2 _))
      have := cdr_l (show (nd 153).1 = _ from rfl) (show (nd 153).2 = _ from rfl) h1 h2 (ih _ rfl)
      simpa using this

theorem eq157 (m : S) (h : m.s1 = m.p2) : Sem (.N 157) m .n { m with s1 := 0, p2 := 0 } := by
  have h1 := n153 _ m rfl
  rw [h] at h1
  simp only [le_refl, if_true, Nat.sub_self] at h1
  exact cdr_n (show (nd 157).1 = _ from rfl) (show (nd 157).2 = _ from rfl) h1 (car_b1 (show (nd 156).1 = _ from rfl) (sem_D0 5 _ rfl))
theorem ne157 (m : S) (h : m.s1 ≠ m.p2) : Sem (.N 157) m (.b 1) { m with s1 := 0, p2 := 0 } := by
  have h1 := n153 _ m rfl
  refine cdr_b 0 (show (nd 157).1 = _ from rfl) (show (nd 157).2 = _ from rfl) h1 (cdr_b 0 (show (nd 156).1 = _ from rfl) (show (nd 156).2 = _ from rfl) (sem_D 5 _ ?_)
    (cdr_b 0 (show (nd 155).1 = _ from rfl) (show (nd 155).2 = _ from rfl) (n154 _) (sem_B 1 _)))
  simp only [S.get]; split <;> omega

/- straight-line code on clean registers -/
def Cl (e : E) (f : S → S) : Prop := ∀ m, m.s1 = 0 → m.s2 = 0 →
  Sem e m .n (f m) ∧ (f m).s1 = 0 ∧ (f m).s2 = 0
def Cs (e : E) (f : S → S) : Prop := ∀ m, m.s1 = 0 → m.s2 = 0 → Sem e m .n (f m)

theorem Cl.seq {n a b f g} (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Cl a f) (k : Cl b g) :
    Cl (.N n) (fun m => g (f m)) := fun m h1 h2 =>
  ⟨cdr_n ha hb (h m h1 h2).1 (k _ (h m h1 h2).2.1 (h m h1 h2).2.2).1,
    (k _ (h m h1 h2).2.1 (h m h1 h2).2.2).2⟩
theorem Cl.tail {n a b f g} (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Cl a f) (k : Cs b g) :
    Cs (.N n) (fun m => g (f m)) := fun m h1 h2 =>
  cdr_n ha hb (h m h1 h2).1 (k _ (h m h1 h2).2.1 (h m h1 h2).2.2)

def fI (m : S) : S := { m with tw := m.tw + 1 }
def f51 (m : S) : S := { m with tw := m.tw + 2 }
def f38 (m : S) : S := { m with ws := P m.tw m.ws, tw := 0 }
def f41 (m : S) : S := { m with tw := m.tw + m.p1 }
def f45 (m : S) : S := { m with tw := m.tw + m.p2 }
def f61 (m : S) : S := { m with tw := m.tw + m.ac }
def f56 (m : S) : S := { m with tw := 4 * P (unP m.ws).1 m.tw, ws := (unP m.ws).2 }
def f20 (m : S) : S := { m with ac := m.ac + (unP m.pl).1, pl := (unP m.pl).2 }
def f23 (m : S) : S := { m with p1 := m.p1 + (unP m.pl).1, pl := (unP m.pl).2 }
def f59 (m : S) : S := { m with p2 := m.p2 + (unP m.pl).1, pl := (unP m.pl).2 }
def f64 (m : S) : S := { m with tw := m.tw + (unP m.pl).1, pl := (unP m.pl).2 }
def f173 (m : S) : S := { m with p2 := m.p2 + (unP m.ws).1, ws := (unP m.ws).2 }

theorem cI : Cl (.I 1) fI := fun m h1 h2 => ⟨sem_I 1 m, h1, h2⟩
theorem c51 : Cl (.N 51) f51 := fun m h1 h2 => ⟨n51 m, h1, h2⟩
theorem c38 : Cl (.N 38) f38 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 38).1 = _ from rfl) (show (nd 38).2 = _ from rfl) (n24 _) (cdr_n (show (nd 37).1 = _ from rfl) (show (nd 37).2 = _ from rfl) (n26 _) (cdr_n (show (nd 36).1 = _ from rfl) (show (nd 36).2 = _ from rfl) (n33 _ _ rfl) (n35 _)))
    (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f38] using this
theorem c41 : Cl (.N 41) f41 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 41).1 = _ from rfl) (show (nd 41).2 = _ from rfl) (n40 _) (n22 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f41] using this
theorem c45 : Cl (.N 45) f45 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 45).1 = _ from rfl) (show (nd 45).2 = _ from rfl) (n42 _) (n44 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f45] using this
theorem c61 : Cl (.N 61) f61 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 61).1 = _ from rfl) (show (nd 61).2 = _ from rfl) (n60 _) (n19 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f61] using this
theorem n50 (m : S) (h1 : m.s1 = 0) (h2 : m.s2 = 0) :
    Sem (.N 50) m .n { m with s1 := (unP m.ws).1, ws := (unP m.ws).2 } := by
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only at h1 h2; subst h1; subst h2
  have := cdr_n (show (nd 50).1 = _ from rfl) (show (nd 50).2 = _ from rfl) (n49 _) (n35 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [unP] using this
theorem n17 (m : S) (h1 : m.s1 = 0) (h2 : m.s2 = 0) :
    Sem (.N 17) m .n { m with s1 := (unP m.pl).1, pl := (unP m.pl).2 } := by
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only at h1 h2; subst h1; subst h2
  have := cdr_n (show (nd 17).1 = _ from rfl) (show (nd 17).2 = _ from rfl) (n14 _) (n16 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [unP] using this
theorem c56 : Cl (.N 56) f56 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 56).1 = _ from rfl) (show (nd 56).2 = _ from rfl) (n50 _ rfl rfl) (cdr_n (show (nd 55).1 = _ from rfl) (show (nd 55).2 = _ from rfl) (n33 _ _ rfl) (n54 _))
    (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f56] using this
theorem c20 : Cl (.N 20) f20 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 20).1 = _ from rfl) (show (nd 20).2 = _ from rfl) (n17 _ rfl rfl) (n19 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f20] using this
theorem c23 : Cl (.N 23) f23 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 23).1 = _ from rfl) (show (nd 23).2 = _ from rfl) (n17 _ rfl rfl) (n22 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f23] using this
theorem c59 : Cl (.N 59) f59 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 59).1 = _ from rfl) (show (nd 59).2 = _ from rfl) (n17 _ rfl rfl) (n44 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f59] using this
theorem c64 : Cl (.N 64) f64 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 64).1 = _ from rfl) (show (nd 64).2 = _ from rfl) (n17 _ rfl rfl) (n29 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f64] using this
theorem c173 : Cl (.N 173) f173 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n (show (nd 173).1 = _ from rfl) (show (nd 173).2 = _ from rfl) (n50 _ rfl rfl) (n44 _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f173] using this

def f145 (m : S) : S := { m with s2 := m.s2 + m.ac, s1 := m.s1 + m.ac, ac := 0 }
theorem t145 : Cs (.N 145) f145 := fun m _ _ => n145 m
def f163 (m : S) : S :=
  { m with tw := if m.s1 = m.p2 ∨ m.s2 = m.p1 then 0 else m.tw, s1 := 0, s2 := 0, p1 := 0, p2 := 0 }
theorem n159 (m : S) : Sem (.N 159) m .n
    { m with tw := if m.s1 = m.p2 then 0 else m.tw, s1 := 0, p2 := 0 } := by
  by_cases h : m.s1 = m.p2
  · rw [if_pos h]; exact cdr_n (show (nd 159).1 = _ from rfl) (show (nd 159).2 = _ from rfl) (eq157 m h) (n158 _)
  · rw [if_neg h]; exact car_b1 (show (nd 159).1 = _ from rfl) (ne157 m h)
theorem n163 (m : S) : Sem (.N 163) m .n (f163 m) := by
  have := cdr_n (show (nd 163).1 = _ from rfl) (show (nd 163).2 = _ from rfl) (cdr_n (show (nd 162).1 = _ from rfl) (show (nd 162).2 = _ from rfl) (n159 m) (cdr_n (show (nd 161).1 = _ from rfl) (show (nd 161).2 = _ from rfl) (n10 _) (n160 _))) (n159 _)
  refine cast ?_ this
  congr 1
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only [f163, S.mk.injEq, Nat.zero_add]
  by_cases h1 : a6 = a5 <;> by_cases h2 : a7 = a4 <;> simp [h1, h2]

end K230
end T5

section T6
namespace K230
open Relation
def f46 (m : S) : S := f45 (f38 m)
theorem c46 : Cl (.N 46) f46 := Cl.seq (f := f38) (g := f45) (show (nd 46).1 = _ from rfl) (show (nd 46).2 = _ from rfl) c38 c45
def f47 (m : S) : S := f46 (f41 m)
theorem c47 : Cl (.N 47) f47 := Cl.seq (f := f41) (g := f46) (show (nd 47).1 = _ from rfl) (show (nd 47).2 = _ from rfl) c41 c46
def f48 (m : S) : S := f47 (f38 m)
theorem c48 : Cl (.N 48) f48 := Cl.seq (f := f38) (g := f47) (show (nd 48).1 = _ from rfl) (show (nd 48).2 = _ from rfl) c38 c47
def f57 (m : S) : S := f51 (f56 m)
theorem c57 : Cl (.N 57) f57 := Cl.seq (f := f56) (g := f51) (show (nd 57).1 = _ from rfl) (show (nd 57).2 = _ from rfl) c56 c51
def f58 (m : S) : S := f57 (f48 m)
theorem c58 : Cl (.N 58) f58 := Cl.seq (f := f48) (g := f57) (show (nd 58).1 = _ from rfl) (show (nd 58).2 = _ from rfl) c48 c57
def f62 (m : S) : S := f61 (f38 m)
theorem c62 : Cl (.N 62) f62 := Cl.seq (f := f38) (g := f61) (show (nd 62).1 = _ from rfl) (show (nd 62).2 = _ from rfl) c38 c61
def f63 (m : S) : S := f38 (f62 m)
theorem c63 : Cl (.N 63) f63 := Cl.seq (f := f62) (g := f38) (show (nd 63).1 = _ from rfl) (show (nd 63).2 = _ from rfl) c62 c38
def f65 (m : S) : S := f56 (f64 m)
theorem c65 : Cl (.N 65) f65 := Cl.seq (f := f64) (g := f56) (show (nd 65).1 = _ from rfl) (show (nd 65).2 = _ from rfl) c64 c56
def f66 (m : S) : S := f65 (f63 m)
theorem c66 : Cl (.N 66) f66 := Cl.seq (f := f63) (g := f65) (show (nd 66).1 = _ from rfl) (show (nd 66).2 = _ from rfl) c63 c65
def f67 (m : S) : S := f41 (f38 m)
theorem c67 : Cl (.N 67) f67 := Cl.seq (f := f38) (g := f41) (show (nd 67).1 = _ from rfl) (show (nd 67).2 = _ from rfl) c38 c41
def f68 (m : S) : S := f56 (f67 m)
theorem c68 : Cl (.N 68) f68 := Cl.seq (f := f67) (g := f56) (show (nd 68).1 = _ from rfl) (show (nd 68).2 = _ from rfl) c67 c56
def f69 (m : S) : S := f68 (f66 m)
theorem c69 : Cl (.N 69) f69 := Cl.seq (f := f66) (g := f68) (show (nd 69).1 = _ from rfl) (show (nd 69).2 = _ from rfl) c66 c68
def f70 (m : S) : S := f69 (f59 m)
theorem c70 : Cl (.N 70) f70 := Cl.seq (f := f59) (g := f69) (show (nd 70).1 = _ from rfl) (show (nd 70).2 = _ from rfl) c59 c69
def f71 (m : S) : S := f62 (f67 m)
theorem c71 : Cl (.N 71) f71 := Cl.seq (f := f67) (g := f62) (show (nd 71).1 = _ from rfl) (show (nd 71).2 = _ from rfl) c67 c62
def f72 (m : S) : S := f56 (f71 m)
theorem c72 : Cl (.N 72) f72 := Cl.seq (f := f71) (g := f56) (show (nd 72).1 = _ from rfl) (show (nd 72).2 = _ from rfl) c71 c56
def f73 (m : S) : S := f62 (f46 m)
theorem c73 : Cl (.N 73) f73 := Cl.seq (f := f46) (g := f62) (show (nd 73).1 = _ from rfl) (show (nd 73).2 = _ from rfl) c46 c62
def f74 (m : S) : S := f56 (f56 m)
theorem c74 : Cl (.N 74) f74 := Cl.seq (f := f56) (g := f56) (show (nd 74).1 = _ from rfl) (show (nd 74).2 = _ from rfl) c56 c56
def f75 (m : S) : S := f74 (f73 m)
theorem c75 : Cl (.N 75) f75 := Cl.seq (f := f73) (g := f74) (show (nd 75).1 = _ from rfl) (show (nd 75).2 = _ from rfl) c73 c74
def f76 (m : S) : S := fI (f56 m)
theorem c76 : Cl (.N 76) f76 := Cl.seq (f := f56) (g := fI) (show (nd 76).1 = _ from rfl) (show (nd 76).2 = _ from rfl) c56 cI
def f77 (m : S) : S := f76 (f67 m)
theorem c77 : Cl (.N 77) f77 := Cl.seq (f := f67) (g := f76) (show (nd 77).1 = _ from rfl) (show (nd 77).2 = _ from rfl) c67 c76
def f78 (m : S) : S := f77 (f62 m)
theorem c78 : Cl (.N 78) f78 := Cl.seq (f := f62) (g := f77) (show (nd 78).1 = _ from rfl) (show (nd 78).2 = _ from rfl) c62 c77
def f79 (m : S) : S := f45 (f63 m)
theorem c79 : Cl (.N 79) f79 := Cl.seq (f := f63) (g := f45) (show (nd 79).1 = _ from rfl) (show (nd 79).2 = _ from rfl) c63 c45
def f80 (m : S) : S := f76 (f79 m)
theorem c80 : Cl (.N 80) f80 := Cl.seq (f := f79) (g := f76) (show (nd 80).1 = _ from rfl) (show (nd 80).2 = _ from rfl) c79 c76
def f81 (m : S) : S := f80 (f51 m)
theorem c81 : Cl (.N 81) f81 := Cl.seq (f := f51) (g := f80) (show (nd 81).1 = _ from rfl) (show (nd 81).2 = _ from rfl) c51 c80
def f82 (m : S) : S := f81 (f78 m)
theorem c82 : Cl (.N 82) f82 := Cl.seq (f := f78) (g := f81) (show (nd 82).1 = _ from rfl) (show (nd 82).2 = _ from rfl) c78 c81
def f83 (m : S) : S := f82 (f56 m)
theorem c83 : Cl (.N 83) f83 := Cl.seq (f := f56) (g := f82) (show (nd 83).1 = _ from rfl) (show (nd 83).2 = _ from rfl) c56 c82
def f84 (m : S) : S := f83 (f75 m)
theorem c84 : Cl (.N 84) f84 := Cl.seq (f := f75) (g := f83) (show (nd 84).1 = _ from rfl) (show (nd 84).2 = _ from rfl) c75 c83
def f85 (m : S) : S := f84 (f72 m)
theorem c85 : Cl (.N 85) f85 := Cl.seq (f := f72) (g := f84) (show (nd 85).1 = _ from rfl) (show (nd 85).2 = _ from rfl) c72 c84
def f86 (m : S) : S := f85 (f70 m)
theorem c86 : Cl (.N 86) f86 := Cl.seq (f := f70) (g := f85) (show (nd 86).1 = _ from rfl) (show (nd 86).2 = _ from rfl) c70 c85
def f87 (m : S) : S := fI (f58 m)
theorem c87 : Cl (.N 87) f87 := Cl.seq (f := f58) (g := fI) (show (nd 87).1 = _ from rfl) (show (nd 87).2 = _ from rfl) c58 cI
def f88 (m : S) : S := f67 (f74 m)
theorem c88 : Cl (.N 88) f88 := Cl.seq (f := f74) (g := f67) (show (nd 88).1 = _ from rfl) (show (nd 88).2 = _ from rfl) c74 c67
def f89 (m : S) : S := f88 (f87 m)
theorem c89 : Cl (.N 89) f89 := Cl.seq (f := f87) (g := f88) (show (nd 89).1 = _ from rfl) (show (nd 89).2 = _ from rfl) c87 c88
def f90 (m : S) : S := f89 (f51 m)
theorem c90 : Cl (.N 90) f90 := Cl.seq (f := f51) (g := f89) (show (nd 90).1 = _ from rfl) (show (nd 90).2 = _ from rfl) c51 c89
def f91 (m : S) : S := f57 (f71 m)
theorem c91 : Cl (.N 91) f91 := Cl.seq (f := f71) (g := f57) (show (nd 91).1 = _ from rfl) (show (nd 91).2 = _ from rfl) c71 c57
def f92 (m : S) : S := fI (f38 m)
theorem c92 : Cl (.N 92) f92 := Cl.seq (f := f38) (g := fI) (show (nd 92).1 = _ from rfl) (show (nd 92).2 = _ from rfl) c38 cI
def f93 (m : S) : S := f56 (f92 m)
theorem c93 : Cl (.N 93) f93 := Cl.seq (f := f92) (g := f56) (show (nd 93).1 = _ from rfl) (show (nd 93).2 = _ from rfl) c92 c56
def f94 (m : S) : S := f93 (f57 m)
theorem c94 : Cl (.N 94) f94 := Cl.seq (f := f57) (g := f93) (show (nd 94).1 = _ from rfl) (show (nd 94).2 = _ from rfl) c57 c93
def f95 (m : S) : S := f94 (f93 m)
theorem c95 : Cl (.N 95) f95 := Cl.seq (f := f93) (g := f94) (show (nd 95).1 = _ from rfl) (show (nd 95).2 = _ from rfl) c93 c94
def f96 (m : S) : S := f62 (f95 m)
theorem c96 : Cl (.N 96) f96 := Cl.seq (f := f95) (g := f62) (show (nd 96).1 = _ from rfl) (show (nd 96).2 = _ from rfl) c95 c62
def f97 (m : S) : S := f96 (f91 m)
theorem c97 : Cl (.N 97) f97 := Cl.seq (f := f91) (g := f96) (show (nd 97).1 = _ from rfl) (show (nd 97).2 = _ from rfl) c91 c96
def f98 (m : S) : S := f97 (f90 m)
theorem c98 : Cl (.N 98) f98 := Cl.seq (f := f90) (g := f97) (show (nd 98).1 = _ from rfl) (show (nd 98).2 = _ from rfl) c90 c97
def f99 (m : S) : S := f76 (f48 m)
theorem c99 : Cl (.N 99) f99 := Cl.seq (f := f48) (g := f76) (show (nd 99).1 = _ from rfl) (show (nd 99).2 = _ from rfl) c48 c76
def f100 (m : S) : S := f73 (f88 m)
theorem c100 : Cl (.N 100) f100 := Cl.seq (f := f88) (g := f73) (show (nd 100).1 = _ from rfl) (show (nd 100).2 = _ from rfl) c88 c73
def f101 (m : S) : S := f100 (f99 m)
theorem c101 : Cl (.N 101) f101 := Cl.seq (f := f99) (g := f100) (show (nd 101).1 = _ from rfl) (show (nd 101).2 = _ from rfl) c99 c100
def f102 (m : S) : S := f56 (f57 m)
theorem c102 : Cl (.N 102) f102 := Cl.seq (f := f57) (g := f56) (show (nd 102).1 = _ from rfl) (show (nd 102).2 = _ from rfl) c57 c56
def f103 (m : S) : S := f87 (f102 m)
theorem c103 : Cl (.N 103) f103 := Cl.seq (f := f102) (g := f87) (show (nd 103).1 = _ from rfl) (show (nd 103).2 = _ from rfl) c102 c87
def f104 (m : S) : S := f103 (f91 m)
theorem c104 : Cl (.N 104) f104 := Cl.seq (f := f91) (g := f103) (show (nd 104).1 = _ from rfl) (show (nd 104).2 = _ from rfl) c91 c103
def f105 (m : S) : S := f104 (f46 m)
theorem c105 : Cl (.N 105) f105 := Cl.seq (f := f46) (g := f104) (show (nd 105).1 = _ from rfl) (show (nd 105).2 = _ from rfl) c46 c104
def f106 (m : S) : S := f80 (f78 m)
theorem c106 : Cl (.N 106) f106 := Cl.seq (f := f78) (g := f80) (show (nd 106).1 = _ from rfl) (show (nd 106).2 = _ from rfl) c78 c80
def f107 (m : S) : S := f100 (f106 m)
theorem c107 : Cl (.N 107) f107 := Cl.seq (f := f106) (g := f100) (show (nd 107).1 = _ from rfl) (show (nd 107).2 = _ from rfl) c106 c100
def f108 (m : S) : S := f107 (f105 m)
theorem c108 : Cl (.N 108) f108 := Cl.seq (f := f105) (g := f107) (show (nd 108).1 = _ from rfl) (show (nd 108).2 = _ from rfl) c105 c107
def f109 (m : S) : S := f108 (f51 m)
theorem c109 : Cl (.N 109) f109 := Cl.seq (f := f51) (g := f108) (show (nd 109).1 = _ from rfl) (show (nd 109).2 = _ from rfl) c51 c108
def f110 (m : S) : S := f57 (f56 m)
theorem c110 : Cl (.N 110) f110 := Cl.seq (f := f56) (g := f57) (show (nd 110).1 = _ from rfl) (show (nd 110).2 = _ from rfl) c56 c57
def f111 (m : S) : S := f110 (f109 m)
theorem c111 : Cl (.N 111) f111 := Cl.seq (f := f109) (g := f110) (show (nd 111).1 = _ from rfl) (show (nd 111).2 = _ from rfl) c109 c110
def f112 (m : S) : S := f111 (f102 m)
theorem c112 : Cl (.N 112) f112 := Cl.seq (f := f102) (g := f111) (show (nd 112).1 = _ from rfl) (show (nd 112).2 = _ from rfl) c102 c111
def f113 (m : S) : S := f112 (f101 m)
theorem c113 : Cl (.N 113) f113 := Cl.seq (f := f101) (g := f112) (show (nd 113).1 = _ from rfl) (show (nd 113).2 = _ from rfl) c101 c112
def f114 (m : S) : S := f113 (f83 m)
theorem c114 : Cl (.N 114) f114 := Cl.seq (f := f83) (g := f113) (show (nd 114).1 = _ from rfl) (show (nd 114).2 = _ from rfl) c83 c113
def f115 (m : S) : S := f88 (f91 m)
theorem c115 : Cl (.N 115) f115 := Cl.seq (f := f91) (g := f88) (show (nd 115).1 = _ from rfl) (show (nd 115).2 = _ from rfl) c91 c88
def f116 (m : S) : S := f115 (f58 m)
theorem c116 : Cl (.N 116) f116 := Cl.seq (f := f58) (g := f115) (show (nd 116).1 = _ from rfl) (show (nd 116).2 = _ from rfl) c58 c115
def f117 (m : S) : S := f96 (f87 m)
theorem c117 : Cl (.N 117) f117 := Cl.seq (f := f87) (g := f96) (show (nd 117).1 = _ from rfl) (show (nd 117).2 = _ from rfl) c87 c96
def f118 (m : S) : S := f117 (f116 m)
theorem c118 : Cl (.N 118) f118 := Cl.seq (f := f116) (g := f117) (show (nd 118).1 = _ from rfl) (show (nd 118).2 = _ from rfl) c116 c117
def f119 (m : S) : S := f118 (f114 m)
theorem c119 : Cl (.N 119) f119 := Cl.seq (f := f114) (g := f118) (show (nd 119).1 = _ from rfl) (show (nd 119).2 = _ from rfl) c114 c118
def f120 (m : S) : S := f119 (f98 m)
theorem c120 : Cl (.N 120) f120 := Cl.seq (f := f98) (g := f119) (show (nd 120).1 = _ from rfl) (show (nd 120).2 = _ from rfl) c98 c119
def f121 (m : S) : S := f76 (f73 m)
theorem c121 : Cl (.N 121) f121 := Cl.seq (f := f73) (g := f76) (show (nd 121).1 = _ from rfl) (show (nd 121).2 = _ from rfl) c73 c76
def f122 (m : S) : S := f121 (f62 m)
theorem c122 : Cl (.N 122) f122 := Cl.seq (f := f62) (g := f121) (show (nd 122).1 = _ from rfl) (show (nd 122).2 = _ from rfl) c62 c121
def f123 (m : S) : S := f121 (f46 m)
theorem c123 : Cl (.N 123) f123 := Cl.seq (f := f46) (g := f121) (show (nd 123).1 = _ from rfl) (show (nd 123).2 = _ from rfl) c46 c121
def f124 (m : S) : S := f71 (f123 m)
theorem c124 : Cl (.N 124) f124 := Cl.seq (f := f123) (g := f71) (show (nd 124).1 = _ from rfl) (show (nd 124).2 = _ from rfl) c123 c71
def f125 (m : S) : S := f124 (f56 m)
theorem c125 : Cl (.N 125) f125 := Cl.seq (f := f56) (g := f124) (show (nd 125).1 = _ from rfl) (show (nd 125).2 = _ from rfl) c56 c124
def f126 (m : S) : S := f106 (f71 m)
theorem c126 : Cl (.N 126) f126 := Cl.seq (f := f71) (g := f106) (show (nd 126).1 = _ from rfl) (show (nd 126).2 = _ from rfl) c71 c106
def f127 (m : S) : S := f73 (f73 m)
theorem c127 : Cl (.N 127) f127 := Cl.seq (f := f73) (g := f73) (show (nd 127).1 = _ from rfl) (show (nd 127).2 = _ from rfl) c73 c73
def f128 (m : S) : S := f121 (f127 m)
theorem c128 : Cl (.N 128) f128 := Cl.seq (f := f127) (g := f121) (show (nd 128).1 = _ from rfl) (show (nd 128).2 = _ from rfl) c127 c121
def f129 (m : S) : S := f128 (f110 m)
theorem c129 : Cl (.N 129) f129 := Cl.seq (f := f110) (g := f128) (show (nd 129).1 = _ from rfl) (show (nd 129).2 = _ from rfl) c110 c128
def f130 (m : S) : S := f93 (f56 m)
theorem c130 : Cl (.N 130) f130 := Cl.seq (f := f56) (g := f93) (show (nd 130).1 = _ from rfl) (show (nd 130).2 = _ from rfl) c56 c93
def f131 (m : S) : S := f130 (f93 m)
theorem c131 : Cl (.N 131) f131 := Cl.seq (f := f93) (g := f130) (show (nd 131).1 = _ from rfl) (show (nd 131).2 = _ from rfl) c93 c130
def f132 (m : S) : S := f95 (f131 m)
theorem c132 : Cl (.N 132) f132 := Cl.seq (f := f131) (g := f95) (show (nd 132).1 = _ from rfl) (show (nd 132).2 = _ from rfl) c131 c95
def f133 (m : S) : S := f132 (f129 m)
theorem c133 : Cl (.N 133) f133 := Cl.seq (f := f129) (g := f132) (show (nd 133).1 = _ from rfl) (show (nd 133).2 = _ from rfl) c129 c132
def f134 (m : S) : S := f133 (f126 m)
theorem c134 : Cl (.N 134) f134 := Cl.seq (f := f126) (g := f133) (show (nd 134).1 = _ from rfl) (show (nd 134).2 = _ from rfl) c126 c133
def f135 (m : S) : S := f134 (f125 m)
theorem c135 : Cl (.N 135) f135 := Cl.seq (f := f125) (g := f134) (show (nd 135).1 = _ from rfl) (show (nd 135).2 = _ from rfl) c125 c134
def f136 (m : S) : S := f132 (f110 m)
theorem c136 : Cl (.N 136) f136 := Cl.seq (f := f110) (g := f132) (show (nd 136).1 = _ from rfl) (show (nd 136).2 = _ from rfl) c110 c132
def f137 (m : S) : S := f136 (f136 m)
theorem c137 : Cl (.N 137) f137 := Cl.seq (f := f136) (g := f136) (show (nd 137).1 = _ from rfl) (show (nd 137).2 = _ from rfl) c136 c136
def f138 (m : S) : S := f137 (f110 m)
theorem c138 : Cl (.N 138) f138 := Cl.seq (f := f110) (g := f137) (show (nd 138).1 = _ from rfl) (show (nd 138).2 = _ from rfl) c110 c137
def f139 (m : S) : S := f138 (f135 m)
theorem c139 : Cl (.N 139) f139 := Cl.seq (f := f135) (g := f138) (show (nd 139).1 = _ from rfl) (show (nd 139).2 = _ from rfl) c135 c138
def f140 (m : S) : S := f139 (f122 m)
theorem c140 : Cl (.N 140) f140 := Cl.seq (f := f122) (g := f139) (show (nd 140).1 = _ from rfl) (show (nd 140).2 = _ from rfl) c122 c139
def f141 (m : S) : S := f103 (f99 m)
theorem c141 : Cl (.N 141) f141 := Cl.seq (f := f99) (g := f103) (show (nd 141).1 = _ from rfl) (show (nd 141).2 = _ from rfl) c99 c103
def f142 (m : S) : S := f141 (f62 m)
theorem c142 : Cl (.N 142) f142 := Cl.seq (f := f62) (g := f141) (show (nd 142).1 = _ from rfl) (show (nd 142).2 = _ from rfl) c62 c141
def f143 (m : S) : S := f142 (f99 m)
theorem c143 : Cl (.N 143) f143 := Cl.seq (f := f99) (g := f142) (show (nd 143).1 = _ from rfl) (show (nd 143).2 = _ from rfl) c99 c142
def f144 (m : S) : S := f87 (f62 m)
theorem c144 : Cl (.N 144) f144 := Cl.seq (f := f62) (g := f87) (show (nd 144).1 = _ from rfl) (show (nd 144).2 = _ from rfl) c62 c87
def f146 (m : S) : S := f145 (f131 m)
theorem t146 : Cs (.N 146) f146 := Cl.tail (f := f131) (g := f145) (show (nd 146).1 = _ from rfl) (show (nd 146).2 = _ from rfl) c131 t145
def f147 (m : S) : S := f146 (f131 m)
theorem t147 : Cs (.N 147) f147 := Cl.tail (f := f131) (g := f146) (show (nd 147).1 = _ from rfl) (show (nd 147).2 = _ from rfl) c131 t146
def f148 (m : S) : S := f147 (f102 m)
theorem t148 : Cs (.N 148) f148 := Cl.tail (f := f102) (g := f147) (show (nd 148).1 = _ from rfl) (show (nd 148).2 = _ from rfl) c102 t147
def f149 (m : S) : S := f148 (f144 m)
theorem t149 : Cs (.N 149) f149 := Cl.tail (f := f144) (g := f148) (show (nd 149).1 = _ from rfl) (show (nd 149).2 = _ from rfl) c144 t148
def f164 (m : S) : S := f163 (f149 m)
theorem t164 : Cs (.N 164) f164 := fun m h1 h2 =>
  cdr_n (show (nd 164).1 = _ from rfl) (show (nd 164).2 = _ from rfl) (t149 m h1 h2) (n163 _)
def f165 (m : S) : S := f164 (f143 m)
theorem t165 : Cs (.N 165) f165 := Cl.tail (f := f143) (g := f164) (show (nd 165).1 = _ from rfl) (show (nd 165).2 = _ from rfl) c143 t164
def f166 (m : S) : S := f165 (f140 m)
theorem t166 : Cs (.N 166) f166 := Cl.tail (f := f140) (g := f165) (show (nd 166).1 = _ from rfl) (show (nd 166).2 = _ from rfl) c140 t165
def f167 (m : S) : S := f166 (f120 m)
theorem t167 : Cs (.N 167) f167 := Cl.tail (f := f120) (g := f166) (show (nd 167).1 = _ from rfl) (show (nd 167).2 = _ from rfl) c120 t166
def f168 (m : S) : S := f167 (f86 m)
theorem t168 : Cs (.N 168) f168 := Cl.tail (f := f86) (g := f167) (show (nd 168).1 = _ from rfl) (show (nd 168).2 = _ from rfl) c86 t167
def f169 (m : S) : S := f168 (f58 m)
theorem t169 : Cs (.N 169) f169 := Cl.tail (f := f58) (g := f168) (show (nd 169).1 = _ from rfl) (show (nd 169).2 = _ from rfl) c58 t168

end K230
end T6

section T7
namespace K230

theorem fst_le (z : ℕ) : (unP z).1 ≤ z := by
  have := P_unP z
  have h : ∀ n, n ≤ tri n := fun n => by cases n <;> simp [tri]
  have := h ((unP z).1 + (unP z).2)
  unfold P at *; omega
theorem snd_le (z : ℕ) : (unP z).2 ≤ z := by
  have := P_unP z
  unfold P at *; omega

noncomputable def ev (n : ℕ) (e : ℕ → ZFSet.{0}) : Prop :=
  if h : n = 0 then True else
  if n % 4 = 0 then ev (unP (n / 4)).1 e → ev (unP (n / 4)).2 e
  else if n % 4 = 1 then e (unP (n / 4)).1 ∈ e (unP (n / 4)).2
  else if n % 4 = 2 then ∀ x, ev (unP (n / 4)).2 (Function.update e (unP (n / 4)).1 x)
  else e (unP (n / 4)).1 = e (unP (n / 4)).2
termination_by n
decreasing_by
  · have := fst_le (n / 4); omega
  · have := snd_le (n / 4); omega
  · have := snd_le (n / 4); omega

theorem ev0 (e) : ev 0 e := by rw [ev]; simp
theorem ev_im (a b : ℕ) (e) : ev (4 * P a b) e ↔ (ev a e → ev b e) := by
  by_cases h : P a b = 0
  · have h1 := unP_P' a b
    rw [h] at h1
    have h2 : a = 0 := by simpa [unP] using (congrArg Prod.fst h1).symm
    have h3 : b = 0 := by simpa [unP] using (congrArg Prod.snd h1).symm
    subst h2; subst h3
    simp [h, ev0]
  · rw [ev, dif_neg (by omega), if_pos (by omega), Nat.mul_div_cancel_left _ (by norm_num), unP_P']
theorem ev_el (a b : ℕ) (e) : ev (4 * P a b + 1) e ↔ e a ∈ e b := by
  rw [ev, dif_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (4 * P a b + 1) / 4 = P a b by omega, unP_P']
theorem ev_al (a b : ℕ) (e) : ev (4 * P a b + 2) e ↔ ∀ x, ev b (Function.update e a x) := by
  rw [ev, dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (4 * P a b + 2) / 4 = P a b by omega, unP_P']
theorem ev_eq (a b : ℕ) (e) : ev (4 * P a b + 3) e ↔ e a = e b := by
  rw [ev, dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (4 * P a b + 3) / 4 = P a b by omega, unP_P']
theorem ev1 (e) : ev 1 e ↔ False := by
  have := ev_el 0 0 e
  rw [show 4 * P 0 0 + 1 = 1 from rfl] at this
  rw [this]; simp [ZFSet.mem_irrefl]

theorem fresh : ∀ (n : ℕ) (e e' : ℕ → ZFSet.{0}), (∀ i, i < n → e i = e' i) → (ev n e ↔ ev n e') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e e' h
  by_cases h0 : n = 0
  · subst h0; simp [ev0]
  have h1 := fst_le (n / 4)
  have h2 := snd_le (n / 4)
  rw [ev, dif_neg h0]
  conv_rhs => rw [ev, dif_neg h0]
  have a1 := ih (unP (n / 4)).1 (by omega) e e' (fun i hi => h i (by omega))
  have a2 := ih (unP (n / 4)).2 (by omega) e e' (fun i hi => h i (by omega))
  have a3 := h (unP (n / 4)).1 (by omega)
  have a4 := h (unP (n / 4)).2 (by omega)
  rw [a1, a2, a3, a4]
  have a5 : ∀ x, ev (unP (n / 4)).2 (Function.update e (unP (n / 4)).1 x) ↔
      ev (unP (n / 4)).2 (Function.update e' (unP (n / 4)).1 x) := fun x =>
    ih _ (by omega) _ _ (fun i hi => by
      by_cases hh : i = (unP (n / 4)).1
      · subst hh; simp
      · simp [Function.update_of_ne hh, h i (by omega)])
  simp only [a5]

def Good (n : ℕ) : Prop := ∀ e, ev n e
theorem good0 : Good 0 := ev0
theorem ngood1 : ¬ Good 1 := fun h => (ev1 (fun _ => ∅)).1 (h _)
theorem good_mp {a b : ℕ} (h : Good (4 * P a b)) (k : Good a) : Good b := fun e => (ev_im a b e).1 (h e) (k e)
theorem good_gen (a : ℕ) {b : ℕ} (k : Good b) : Good (4 * P a b + 2) := fun e => (ev_al a b e).2 fun _ => k _

theorem r8 (a b c u : ℕ) : Good (4*P (4*P (4*P c u) a) (4*P (4*P a c) (4*P b c))) := by
  intro e; simp only [ev_im]; tauto
theorem r7 (a b c : ℕ) : Good (4*P (4*P c a+3) (4*P (4*P c b+3) (4*P a b+3))) := by
  intro e; simp only [ev_im, ev_eq]; intro h1 h2; rw [← h1, ← h2]
theorem r6 (a c : ℕ) : Good (4*P (4*P (4*P a (4*P (4*P a c+2) 1)+2) 1) c) := by
  intro e; simp only [ev_im, ev_al, ev1]
  intro h
  by_contra hc
  exact h fun x hx => hc (by simpa using hx (e a))
theorem r5 (a b c : ℕ) : Good (4*P (4*P c a+3) (4*P (4*P c b+1) (4*P a b+1))) := by
  intro e; simp only [ev_im, ev_eq, ev_el]; intro h1 h2; rwa [← h1]
theorem r4 (a b c : ℕ) : Good (4*P (4*P a (4*P b c+2)+2) (4*P b (4*P a c+2)+2)) := by
  intro e; simp only [ev_im, ev_al]
  intro h x y
  by_cases hh : a = b
  · subst hh; simpa using h x y
  · rw [Function.update_comm (Ne.symm hh)]; exact h y x
theorem r3 (a b c : ℕ) : Good (4*P (4*P a b+3) (4*P (4*P c a+1) (4*P c b+1))) := by
  intro e; simp only [ev_im, ev_eq, ev_el]; intro h1 h2; rwa [← h1]
theorem r2 (a b c : ℕ) : Good (4*P (4*P a (4*P b c)+2) (4*P (4*P a b+2) (4*P a c+2))) := by
  intro e; simp only [ev_im, ev_al]; intro h1 h2 x; exact h1 x (h2 x)
theorem r1 (a b : ℕ) : Good (4*P (4*P a (4*P (4*P a b+3) 1)+2) 1) := by
  intro e; simp only [ev_im, ev_al, ev_eq, ev1]
  intro h
  by_cases hh : a = b
  · subst hh; exact h ∅ rfl
  · exact h (e b) (by simp [Function.update_of_ne (Ne.symm hh)])

/- the collection bundle -/
theorem coll (F : ZFSet.{0} → ZFSet.{0} → Prop) (a0 b0 : ZFSet.{0}) : ∃ C : ZFSet.{0},
    (F a0 b0 → b0 ∈ C) ∧ ∀ y, y ∈ C → ∃ x', F x' y ∧ ∀ x, x ⊆ y → ∀ y', F x y' → ∃ y'', F x y'' ∧ y'' ∈ C := by
  classical
  let f : ZFSet.{0} → ZFSet.{0} := fun x => if h : ∃ y, F x y then h.choose else ∅
  have hf : ∀ x y, F x y → F x (f x) := fun x y h => by
    have h' : ∃ y, F x y := ⟨y, h⟩
    simp only [f, dif_pos h']; exact h'.choose_spec
  let _ : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
  let c : ℕ → ZFSet.{0} := fun n => Nat.rec {b0} (fun _ z => ZFSet.image f (ZFSet.powerset (ZFSet.sUnion z))) n
  have hc : ∀ n, c (n + 1) = ZFSet.image f (ZFSet.powerset (ZFSet.sUnion (c n))) := fun _ => rfl
  refine ⟨ZFSet.sep (fun y => ∃ x, F x y) (ZFSet.sUnion (ZFSet.range c)), ?_, ?_⟩
  · intro h
    rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
    exact ⟨⟨c 0, ZFSet.mem_range.2 ⟨0, rfl⟩, by simp [c]⟩, a0, h⟩
  · intro y hy
    rw [ZFSet.mem_sep, ZFSet.mem_sUnion] at hy
    obtain ⟨⟨z, hz, hyz⟩, x', hx'⟩ := hy
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hz
    refine ⟨x', hx', fun x hx y' hy' => ⟨f x, hf x y' hy', ?_⟩⟩
    rw [ZFSet.mem_sep, ZFSet.mem_sUnion]
    refine ⟨⟨c (n + 1), ZFSet.mem_range.2 ⟨n + 1, rfl⟩, ?_⟩, x, hf x y' hy'⟩
    rw [hc, ZFSet.mem_image]
    exact ⟨x, ZFSet.mem_powerset.2 fun w hw => ZFSet.mem_sUnion.2 ⟨y, hyz, hx hw⟩, rfl⟩

theorem ev_n (a : ℕ) (e) : ev (4 * P a 1) e ↔ ¬ ev a e := by rw [ev_im, ev1]
def wa (a b : ℕ) : ℕ := 4 * P (4 * P a (4 * P b 1)) 1
def wex (a b : ℕ) : ℕ := 4 * P (4 * P a (4 * P b 1) + 2) 1
theorem ev_and (a b : ℕ) (e) : ev (wa a b) e ↔ (ev a e ∧ ev b e) := by
  rw [wa, ev_n, ev_im, ev_n]; tauto
theorem ev_ex (a b : ℕ) (e) : ev (wex a b) e ↔ ∃ x, ev b (Function.update e a x) := by
  rw [wex, ev_n, ev_al]; simp only [ev_n, not_forall, not_not]

theorem kpart (a b c : ℕ) (ha : c ≠ a) (hb : c ≠ b) :
    Good (wex c (wa (4*P c (4*P b c+1))
      (4*P b (4*P (4*P b c+1)
        (wex a (wa c (4*P a (4*P (4*P c (4*P (4*P c a+1) (4*P c b+1))+2)
          (4*P b (4*P c (wex b (wa c (4*P b c+1))))+2))+2))))+2))) := by
  intro e
  have fr : ∀ (e' : ℕ → ZFSet.{0}) (z : ZFSet.{0}), ev c (Function.update e' c z) ↔ ev c e' :=
    fun e' z => fresh c _ _ fun i hi => Function.update_of_ne (by omega) _ _
  simp only [ev_ex, ev_and, ev_im, ev_al, ev_el]
  classical
  by_cases hab : a = b
  · subst hab
    refine ⟨if ev c e then {e a} else ∅, ?_⟩
    simp only [Function.update_comm ha, Function.update_idem, fr, Function.update_self,
      Function.update_of_ne ha, Function.update_of_ne (Ne.symm ha)]
    by_cases h : ev c e
    · simp only [h, if_true, ZFSet.mem_singleton, true_implies, true_and]
      rintro y rfl
      exact ⟨e a, by simpa using h, fun x _ y _ => ⟨e a, by simpa using h, rfl⟩⟩
    · simp [h, ZFSet.notMem_empty]
  · obtain ⟨C, h1, h2⟩ := coll (fun x y => ev c (Function.update (Function.update e a x) b y)) (e a) (e b)
    have hba : b ≠ a := Ne.symm hab
    have cm : ∀ (e' : ℕ → ZFSet.{0}) x y, Function.update (Function.update e' b y) a x =
        Function.update (Function.update e' a x) b y := fun e' x y => Function.update_comm hba _ _ _
    refine ⟨C, ?_⟩
    simp only [Function.update_comm ha, Function.update_comm hb, Function.update_idem, fr,
      Function.update_self, Function.update_of_ne (Ne.symm ha),
      Function.update_of_ne hb, Function.update_of_ne (Ne.symm hb), cm,
      Function.update_of_ne hab]
    refine ⟨fun h => h1 (by simpa using h), fun y hy => ?_⟩
    obtain ⟨x', h3, h4⟩ := h2 y hy
    exact ⟨x', h3, fun x hx y' hy' => h4 x (fun w hw => hx w hw) y' hy'⟩

theorem vac (a b c : ℕ) (ha : c ≠ a) (hb : c ≠ b) :
    Good (wa (4*P (4*P a b+1) (4*P c (4*P a b+1)+2)) (4*P (4*P a b+3) (4*P c (4*P a b+3)+2))) := by
  intro e
  simp only [ev_and, ev_im, ev_al, ev_el, ev_eq, Function.update_of_ne (Ne.symm ha),
    Function.update_of_ne (Ne.symm hb)]
  exact ⟨fun h _ => h, fun h _ => h⟩
theorem good_and {a b : ℕ} (h : Good a) (k : Good b) : Good (wa a b) := fun e => (ev_and a b e).2 ⟨h e, k e⟩

end K230
end T7

section TB
namespace K230
open Relation

/- the bootstrap, on tapes packed into numbers -/
def bw (q R : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight hx (Nat.mul (nat_lit 10) (Nat.add (Nat.mul (nat_lit 2) q)
    (Nat.mod R (nat_lit 2))))) (nat_lit 1024)
def bone (q L R : ℕ) : Option (ℕ × ℕ × ℕ) :=
  Bool.rec none
    ((fun w => Bool.rec
      (some (Nat.div w (nat_lit 4), Nat.div L (nat_lit 2),
        Nat.add (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (nat_lit 2) (Nat.div R (nat_lit 2)))
          (Nat.mod (Nat.div w (nat_lit 2)) (nat_lit 2)))) (Nat.mod L (nat_lit 2))))
      (some (Nat.div w (nat_lit 4),
        Nat.add (Nat.mul (nat_lit 2) L) (Nat.mod (Nat.div w (nat_lit 2)) (nat_lit 2)),
        Nat.div R (nat_lit 2)))
      (Nat.beq (Nat.mod w (nat_lit 2)) (nat_lit 1))) (bw q R))
    (Nat.ble (Nat.succ q) (nat_lit 230))
def brun (n : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ) :=
  Nat.rec bone (fun _ ih q L R =>
    Option.rec none (fun c => Prod.rec (fun q c => Prod.rec (fun L R => ih q L R) c) c) (ih q L R)) n

def nt (L R : ℕ) : ℤ → Fin 2
  | .ofNat n => bf (R.testBit n)
  | .negSucc n => bf (L.testBit n)
def Nc (q L R : ℕ) : Cn := (Fin.ofNat 231 q, nt L R)
def ofL : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * ofL l + b.toNat

theorem ofL_tb : ∀ (l : List Bool) (n : ℕ), (ofL l).testBit n = l.getD n false
  | [], n => by simp [ofL]
  | b :: l, 0 => by cases b <;> simp [ofL, Nat.testBit_zero]
  | b :: l, n + 1 => by
    rw [Nat.testBit_succ, show ofL (b :: l) / 2 = ofL l by cases b <;> simp [ofL]; omega, ofL_tb l n]
    simp

theorem ofL_surj (n : ℕ) : ∃ l, ofL l = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact ⟨[], rfl⟩
    · obtain ⟨l, hl⟩ := ih (n / 2) (by omega)
      refine ⟨Nat.beq (n % 2) 1 :: l, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · rw [e]; show 2 * ofL l + 0 = n; omega
      · rw [e]; show 2 * ofL l + 1 = n; omega

theorem Nc_ofL (q l r) : Nc q (ofL l) (ofL r) = C q l r := by
  unfold Nc C; congr 1; funext i
  rcases i with n | n <;> simp only [nt, tp, ofL_tb]

theorem bone_sound {q L R q' L' R'} (h : bone q L R = some (q', L', R')) :
    Rs (Nc q L R) (Nc q' L' R') := by
  obtain ⟨l, rfl⟩ := ofL_surj L
  obtain ⟨r, hr⟩ := ofL_surj (R / 2)
  obtain ⟨b, hb⟩ : ∃ b : Bool, R % 2 = b.toNat := by
    rcases Nat.mod_two_eq_zero_or_one R with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  have hR : R = ofL (b :: r) := by simp only [ofL, hr, ← hb]; omega
  have hw : bw q R = wd q b := by
    show (hx >>> (10 * (2 * q + R % 2))) % 1024 = _
    rw [hb]; cases b <;> rfl
  have hw2 : wd q b / 2 % 2 = (wr q b).toNat := by
    unfold wr; rcases Nat.mod_two_eq_zero_or_one (wd q b / 2) with e | e <;> rw [e] <;> rfl
  unfold bone at h
  rw [hw] at h
  cases hq : Nat.ble (Nat.succ q) 230 with
  | false => rw [hq] at h; simp at h
  | true =>
    have hq' : q < 230 := Nat.le_of_ble_eq_true hq
    rw [hq] at h
    cases hm : Nat.beq (Nat.mod (wd q b) 2) 1 with
    | true =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have h1 := step_R hq' (b := b) hm l r
      rw [← Nc_ofL, ← Nc_ofL, ← hR] at h1
      simp only [ofL, hr, ← hw2] at h1
      exact h1
    | false =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have h1 := step_L hq' (b := b) hm l r
      have h2 : ∃ x l', Z (nx q b) l (wr q b :: r) = C (nx q b) l' (x :: wr q b :: r) ∧
          ofL l / 2 = ofL l' ∧ ofL l % 2 = x.toNat := by
        cases l with
        | nil => exact ⟨false, [], rfl, rfl, rfl⟩
        | cons x l => exact ⟨x, l, rfl, by cases x <;> simp [ofL]; omega,
            by cases x <;> simp [ofL]⟩
      obtain ⟨x, l', e1, e2, e3⟩ := h2
      rw [e1, ← Nc_ofL, ← Nc_ofL, ← hR, ← e2] at h1
      simp only [ofL, hr, ← hw2, ← e3] at h1
      exact h1

theorem brun_sound : ∀ (n : ℕ) {q L R q' L' R'}, brun n q L R = some (q', L', R') →
    Rt (Nc q L R) (Nc q' L' R')
  | 0, _, _, _, _, _, _, h => .single (bone_sound h)
  | n + 1, q, L, R, q', L', R', h => by
    have e : brun (n + 1) q L R = Option.rec none
      (fun c => Prod.rec (fun q c => Prod.rec (fun L R => brun n q L R) c) c) (brun n q L R) := rfl
    rw [e] at h
    cases h1 : brun n q L R with
    | none => rw [h1] at h; simp at h
    | some c =>
      obtain ⟨q1, L1, R1⟩ := c
      rw [h1] at h
      exact (brun_sound n h1).trans (brun_sound n h)

def bootR : List Bool := rp 181 false ++ true :: sR ([0, 0, 0, 3, 0, 0, 3, 0, 0] ++ List.replicate 167 1)

private theorem bt0 : brun 11 (0) (0x0) (0x0) = some (94, 0x68febd, 0x25ad) := by decide +kernel
private theorem bt1 : brun 11 (94) (0x68febd) (0x25ad) = some (75, 0x0, 0x36dad7575038e00) := by decide +kernel
private theorem bt2 : brun 11 (75) (0x0) (0x36dad7575038e00) = some (75, 0x0, 0x36db16dd55fcd8e00) := by decide +kernel
private theorem bt3 : brun 11 (75) (0x0) (0x36db16dd55fcd8e00) = some (2, 0x1d9ff, 0xdb6db6b5c55f) := by decide +kernel
private theorem bt4 : brun 11 (2) (0x1d9ff) (0xdb6db6b5c55f) = some (10, 0x7a5000, 0x36db6db56aeab) := by decide +kernel
private theorem bt5 : brun 11 (10) (0x7a5000) (0x36db6db56aeab) = some (38, 0x7a5, 0x36db6db6d5abaa8019) := by decide +kernel
private theorem bt6 : brun 11 (38) (0x7a5) (0x36db6db6d5abaa8019) = some (10, 0x2a000, 0xdb6db6db555d57ff) := by decide +kernel
private theorem bt7 : brun 11 (10) (0x2a000) (0xdb6db6db555d57ff) = some (54, 0xb8ffff, 0x36db6db6db6ad5d6bf) := by decide +kernel
private theorem bt8 : brun 11 (54) (0xb8ffff) (0x36db6db6db6ad5d6bf) = some (97, 0xc60, 0x36db6db6db6dabb5d57ffff) := by decide +kernel
private theorem bt9 : brun 11 (97) (0xc60) (0x36db6db6db6dabb5d57ffff) = some (35, 0xd7fff, 0x36db6db6db6db6babaa800) := by decide +kernel
private theorem bt10 : brun 11 (35) (0xd7fff) (0x36db6db6db6db6babaa800) = some (2, 0x3af, 0xdb6db6db6db6dabadd57fffff) := by decide +kernel
private theorem bt11 : brun 11 (2) (0x3af) (0xdb6db6db6db6dabadd57fffff) = some (75, 0x0, 0xdb6db6db6db6dababaa800005abc) := by decide +kernel
private theorem bt12 : brun 11 (75) (0x0) (0xdb6db6db6db6dababaa800005abc) = some (35, 0x53ffffff, 0xdb6db6db6db6dababaa8) := by decide +kernel
private theorem bt13 : brun 11 (35) (0x53ffffff) (0xdb6db6db6db6dababaa8) = some (2, 0x5, 0xdb6db6db6db6db6d55d4bfffffff2) := by decide +kernel
private theorem bt14 : brun 11 (2) (0x5) (0xdb6db6db6db6db6d55d4bfffffff2) = some (2, 0x0, 0xdb6db6db6db6db6db75abaebfffffffba) := by decide +kernel
private theorem bt15 : brun 11 (2) (0x0) (0xdb6db6db6db6db6db75abaebfffffffba) = some (1, 0x17, 0x36db6db6db6db6db6db57abaea00000000) := by decide +kernel
private theorem bt16 : brun 11 (1) (0x17) (0x36db6db6db6db6db6db57abaea00000000) = some (33, 0x634f, 0xdb6db6db6db6db6db6dabdaeb5ffffff) := by decide +kernel
private theorem bt17 : brun 11 (33) (0x634f) (0xdb6db6db6db6db6db6dabdaeb5ffffff) = some (34, 0x0, 0x36db6db6db6db6db6db6daf1755ffffffff9180) := by decide +kernel
private theorem bt18 : brun 11 (34) (0x0) (0x36db6db6db6db6db6db6daf1755ffffffff9180) = some (2, 0x667fffff, 0xdb6db6db6db6db6db6db6af5745fff) := by decide +kernel
private theorem bt19 : brun 11 (2) (0x667fffff) (0xdb6db6db6db6db6db6db6af5745fff) = some (2, 0x1c4fffffffff5, 0x36db6db6db6db6db6db6db578ba) := by decide +kernel
private theorem bt20 : brun 11 (2) (0x1c4fffffffff5) (0x36db6db6db6db6db6db6db578ba) = some (1, 0x1c6e0000000, 0x36db6db6db6db6db6db6db6daf57550) := by decide +kernel
private theorem bt21 : brun 11 (1) (0x1c6e0000000) (0x36db6db6db6db6db6db6db6daf57550) = some (35, 0x1dbfffff, 0x36db6db6db6db6db6db6db6d5eaeaa0000) := by decide +kernel
private theorem bt22 : brun 11 (35) (0x1dbfffff) (0x36db6db6db6db6db6db6db6d5eaeaa0000) = some (1, 0x1f0800000, 0x36db6db6db6db6db6db6db6dabd5eaa000) := by decide +kernel
private theorem bt23 : brun 11 (1) (0x1f0800000) (0x36db6db6db6db6db6db6db6dabd5eaa000) = some (48, 0x1f11ffffffff, 0x36db6db6db6db6db6db6db6dabd5eab) := by decide +kernel
private theorem bt24 : brun 11 (48) (0x1f11ffffffff) (0x36db6db6db6db6db6db6db6dabd5eab) = some (54, 0x7c43ffffffff, 0xdb6db6db6db6db6db6db6db6db5eadab) := by decide +kernel
private theorem bt25 : brun 11 (54) (0x7c43ffffffff) (0xdb6db6db6db6db6db6db6db6db5eadab) = some (1, 0x7c50000000, 0xdb6db6db6db6db6db6db6db6db6ebd575400) := by decide +kernel
private theorem bt26 : brun 11 (1) (0x7c50000000) (0xdb6db6db6db6db6db6db6db6db6ebd575400) = some (1, 0x7c6, 0xdb6db6db6db6db6db6db6db6db6dbd7aaf54000000000) := by decide +kernel
private theorem bt27 : brun 11 (1) (0x7c6) (0xdb6db6db6db6db6db6db6db6db6dbd7aaf54000000000) = some (48, 0x7c73ffffff, 0xdb6db6db6db6db6db6db6db6db6db6bd5bd5fff) := by decide +kernel
private theorem bt28 : brun 11 (48) (0x7c73ffffff) (0xdb6db6db6db6db6db6db6db6db6db6bd5bd5fff) = some (35, 0x7c6fffffff, 0xdb6db6db6db6db6db6db6db6db6db6d5eaf7aa000) := by decide +kernel
private theorem bt29 : brun 11 (35) (0x7c6fffffff) (0xdb6db6db6db6db6db6db6db6db6db6d5eaf7aa000) = some (35, 0x7ccbf, 0xdb6db6db6db6db6db6db6db6db6db6d5eaf75400000000) := by decide +kernel
private theorem bt30 : brun 11 (35) (0x7ccbf) (0xdb6db6db6db6db6db6db6db6db6db6d5eaf75400000000) = some (10, 0x1f320000, 0x36db6db6db6db6db6db6db6db6db6db6daf6bdabffffff) := by decide +kernel
private theorem bt31 : brun 11 (10) (0x1f320000) (0x36db6db6db6db6db6db6db6db6db6db6daf6bdabffffff) = some (2, 0x1f30ff, 0x36db6db6db6db6db6db6db6db6db6db6db75eebd2bffffffff) := by decide +kernel
private theorem bt32 : brun 11 (2) (0x1f30ff) (0x36db6db6db6db6db6db6db6db6db6db6db75eebd2bffffffff) = some (35, 0x1f31, 0x36db6db6db6db6db6db6db6db6db6db6db6debdebd540000000000) := by decide +kernel
private theorem bt33 : brun 11 (35) (0x1f31) (0x36db6db6db6db6db6db6db6db6db6db6db6debdebd540000000000) = some (3, 0x1f, 0x36db6db6db6db6db6db6db6db6db6db6db6dbaf7d7aaffffffffffd6c) := by decide +kernel
private theorem bt34 : brun 11 (3) (0x1f) (0x36db6db6db6db6db6db6db6db6db6db6db6dbaf7d7aaffffffffffd6c) = some (35, 0x7cdb7fffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6d5efaf6a800) := by decide +kernel
private theorem bt35 : brun 11 (35) (0x7cdb7fffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6d5efaf6a800) = some (15, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6dabdf5ed500000000000133e0) := by decide +kernel
private theorem bt36 : brun 11 (15) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6dabdf5ed500000000000133e0) = some (75, 0x0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db5efd7b57fffffffffff8cf8) := by decide +kernel
private theorem bt37 : brun 11 (75) (0x0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db5efd7b57fffffffffff8cf8) = some (54, 0x7ccc7ffffffffffd57afef5db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt38 : brun 11 (54) (0x7ccc7ffffffffffd57afef5db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6) = some (0, 0x7cd87ffffffffffeabd7fbd6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x0) := by decide +kernel
private theorem bt39 : brun 11 (0) (0x7cd87ffffffffffeabd7fbd6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x0) = some (35, 0x7cdaffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6af7faf6a80000000) := by decide +kernel
private theorem bt40 : brun 11 (35) (0x7cdaffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6af7faf6a80000000) = some (54, 0x7cc8ffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf55ffffff) := by decide +kernel
private theorem bt41 : brun 11 (54) (0x7cc8ffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf55ffffff) = some (3, 0x7cd3ffffffffffffaaf5ff7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6da5) := by decide +kernel
private theorem bt42 : brun 11 (3) (0x7cd3ffffffffffffaaf5ff7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6da5) = some (1, 0x7cdc0000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db57bff5eaa00000) := by decide +kernel
private theorem bt43 : brun 11 (1) (0x7cdc0000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db57bff5eaa00000) = some (35, 0x1f3c7ffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf5500) := by decide +kernel
private theorem bt44 : brun 11 (35) (0x1f3c7ffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf5500) = some (2, 0x7cf5, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf757ffffffffffff) := by decide +kernel
private theorem bt45 : brun 11 (2) (0x7cf5) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf757ffffffffffff) = some (2, 0x1f3bfffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf7d5ffffffff) := by decide +kernel
private theorem bt46 : brun 11 (2) (0x1f3bfffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5effaf7d5ffffffff) = some (0, 0x7cf27ffffffffffff57f7aff7ab6db6db6db6db6d, 0xdb6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt47 : brun 11 (0) (0x7cf27ffffffffffff57f7aff7ab6db6db6db6db6d) (0xdb6db6db6db6db6db6db6db6db6db6db6) = some (0, 0x1f3d9ffffffffffffd5ff7aff7ab6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt48 : brun 11 (0) (0x1f3d9ffffffffffffd5ff7aff7ab6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (40, 0x7cf07ffffffffffffabff7afef56db6db6db6db6db6db6db6db6d, 0xdb6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt49 : brun 11 (40) (0x7cf07ffffffffffffabff7afef56db6db6db6db6db6db6db6db6d) (0xdb6db6db6db6db6db6db6db6d) = some (0, 0x7cf47ffffffffffffabffdebfbd5b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x0) := by decide +kernel
private theorem bt50 : brun 11 (0) (0x7cf47ffffffffffffabffdebfbd5b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x0) = some (40, 0x7ce3fffffffffffffd5fff7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57bf5) := by decide +kernel
private theorem bt51 : brun 11 (40) (0x7ce3fffffffffffffd5fff7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57bf5) = some (54, 0x1f3c9fffffffffffff57fff7afdeadb6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6) := by decide +kernel
private theorem bt52 : brun 11 (54) (0x1f3c9fffffffffffff57fff7afdeadb6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6) = some (0, 0x1f3d9fffffffffffff57fffdebf7ab6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt53 : brun 11 (0) (0x1f3d9fffffffffffff57fffdebf7ab6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6db6db6db6) = some (54, 0x7cf07ffffffffffffeaffffdebef56db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0xdb6db6) := by decide +kernel
private theorem bt54 : brun 11 (54) (0x7cf07ffffffffffffeaffffdebef56db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0xdb6db6) = some (0, 0x7cf47ffffffffffffeafffff7afbd5, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt55 : brun 11 (0) (0x7cf47ffffffffffffeafffff7afbd5) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (2, 0x1f3bf, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5efaf7ffffd5fffffffffffff) := by decide +kernel
private theorem bt56 : brun 11 (2) (0x1f3bf) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5efaf7ffffd5fffffffffffff) = some (2, 0x7cf2fffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6af7af7ffffcafff) := by decide +kernel
private theorem bt57 : brun 11 (2) (0x7cf2fffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6af7af7ffffcafff) = some (1, 0x7cf60000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabdebdfffffea8) := by decide +kernel
private theorem bt58 : brun 11 (1) (0x7cf60000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabdebdfffffea8) = some (1, 0x7cf00000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57baf7fffffd50000000000) := by decide +kernel
private theorem bt59 : brun 11 (1) (0x7cf00000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57baf7fffffd50000000000) = some (40, 0x1f3c9fffffffffffffeaffffffef5deadb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6d) := by decide +kernel
private theorem bt60 : brun 11 (40) (0x1f3c9fffffffffffffeaffffffef5deadb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6d) = some (64, 0x1f3d9ffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6af75effffffe57fffffffff) := by decide +kernel
private theorem bt61 : brun 11 (64) (0x1f3d9ffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6af75effffffe57fffffffff) = some (112, 0x7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57b5efffffff2bffffffffffffff0f3) := by decide +kernel
private theorem bt62 : brun 11 (112) (0x7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57b5efffffff2bffffffffffffff0f3) = some (10, 0x7cf40000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5ed7bfffffffabffffffffff) := by decide +kernel
private theorem bt63 : brun 11 (10) (0x7cf40000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5ed7bfffffffabffffffffff) = some (0, 0x1f3d9ffffffffffffff57fffffffdeb7ab6db6db6db6db6db6db6db6db6db6db6db6db6db6db6, 0x36db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt64 : brun 11 (0) (0x1f3d9ffffffffffffff57fffffffdeb7ab6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) (0x36db6db6db6db6db6db6db6d) = some (0, 0x1f3c1ffffffffffffffabffffffff7abd5b6db6db6db6db6db6db6, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt65 : brun 11 (0) (0x1f3c1ffffffffffffffabffffffff7abd5b6db6db6db6db6db6db6) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (143, 0x1f, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abdffffffffd5000000000000000bc) := by decide +kernel
private theorem bt66 : brun 11 (143) (0x1f) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abdffffffffd5000000000000000bc) = some (94, 0x1f3d9ffffffffffffffabffffffffef57ab6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db) := by decide +kernel
private theorem bt67 : brun 11 (94) (0x1f3d9ffffffffffffffabffffffffef57ab6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db) = some (1, 0x1f600000000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf7ffffffffaa00000) := by decide +kernel
private theorem bt68 : brun 11 (1) (0x1f600000000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf7ffffffffaa00000) = some (54, 0x7d1ff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7abdffffffffd5ffffffffffffff) := by decide +kernel
private theorem bt69 : brun 11 (54) (0x7d1ff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7abdffffffffd5ffffffffffffff) = some (0, 0x7d1fff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dd7abdffffffff95fffffffffffff) := by decide +kernel
private theorem bt70 : brun 11 (0) (0x7d1fff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dd7abdffffffff95fffffffffffff) = some (25, 0x1f4ffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6f5eaf7fffffffeafff) := by decide +kernel
private theorem bt71 : brun 11 (25) (0x1f4ffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6f5eaf7fffffffeafff) = some (2, 0x7d7ffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7d7abdffffffff57) := by decide +kernel
private theorem bt72 : brun 11 (2) (0x7d7ffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7d7abdffffffff57) = some (1, 0x7dc00000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fd7abdfffffffea800000000) := by decide +kernel
private theorem bt73 : brun 11 (1) (0x7dc00000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fd7abdfffffffea800000000) = some (54, 0x7d8fffffffffffffffffabff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfd7abdfffff) := by decide +kernel
private theorem bt74 : brun 11 (54) (0x7d8fffffffffffffffffabff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfd7abdfffff) = some (54, 0x1f63fffffffffffffffff57ffffffef57aff6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt75 : brun 11 (54) (0x1f63fffffffffffffffff57ffffffef57aff6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6) = some (0, 0x1f63fffffffffffffffffabffffffef57affb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt76 : brun 11 (0) (0x1f63fffffffffffffffffabffffffef57affb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6) = some (64, 0x7d8ffffffffffffffffff57fffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7f97abdf) := by decide +kernel
private theorem bt77 : brun 11 (64) (0x7d8ffffffffffffffffff57fffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7f97abdf) = some (51, 0x7d9ffffffffffffffffffabffffffbd5e, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffd) := by decide +kernel
private theorem bt78 : brun 11 (51) (0x7d9ffffffffffffffffffabffffffbd5e) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffd) = some (35, 0x1f6ffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ff5eaf7fffffea8000000000000) := by decide +kernel
private theorem bt79 : brun 11 (35) (0x1f6ffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ff5eaf7fffffea8000000000000) = some (66, 0x7d1ffffffffffffffffffea, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffd7abdffffff) := by decide +kernel
private theorem bt80 : brun 11 (66) (0x7d1ffffffffffffffffffea) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffd7abdffffff) = some (2, 0x7d7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffd7abdffffff57ffffffffffffffffff) := by decide +kernel
private theorem bt81 : brun 11 (2) (0x7d7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffd7abdffffff57ffffffffffffffffff) = some (10, 0x7dc0000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffd7abdfffffeafffffffff) := by decide +kernel
private theorem bt82 : brun 11 (10) (0x7dc0000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffd7abdfffffeafffffffff) = some (54, 0x7d8fffffffffffffffffffabfffffbd5ebfffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt83 : brun 11 (54) (0x7d8fffffffffffffffffffabfffffbd5ebfffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6) = some (94, 0x7d8fffffffffffffffffffd5fffffbd5ebfffdb6db6db6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt84 : brun 11 (94) (0x7d8fffffffffffffffffffd5fffffbd5ebfffdb6db6db6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (2, 0x7d9fffffffffffffffffffeaff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfff97abdfff) := by decide +kernel
private theorem bt85 : brun 11 (2) (0x7d9fffffffffffffffffffeaff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfff97abdfff) = some (1, 0x1f6000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffff5eaf7ffffaa00000000000000000) := by decide +kernel
private theorem bt86 : brun 11 (1) (0x1f6000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffff5eaf7ffffaa00000000000000000) = some (2, 0x7d3fffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffd7abdffffcafffffff) := by decide +kernel
private theorem bt87 : brun 11 (2) (0x7d3fffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffd7abdffffcafffffff) = some (1, 0x7dc00000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffd7abdffffd5000000000) := by decide +kernel
private theorem bt88 : brun 11 (1) (0x7dc00000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffd7abdffffd5000000000) = some (40, 0x1f63ffffffffffffffffffff57fffef57afffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt89 : brun 11 (40) (0x1f63ffffffffffffffffffff57fffef57afffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6d) = some (94, 0x1f63ffffffffffffffffffffabfffef57afffffb6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt90 : brun 11 (94) (0x1f63ffffffffffffffffffffabfffef57afffffb6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (2, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffd7abdfffeafffffffffffffffffffffdbe) := by decide +kernel
private theorem bt91 : brun 11 (2) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffd7abdfffeafffffffffffffffffffffdbe) = some (0, 0x7d1fffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffd7abdfffcaff) := by decide +kernel
private theorem bt92 : brun 11 (0) (0x7d1fffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffd7abdfffcaff) = some (75, 0x0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffff5eaf7fff540000000000000000000002f8) := by decide +kernel
private theorem bt93 : brun 11 (75) (0x0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffff5eaf7fff540000000000000000000002f8) = some (40, 0x1f63fffffffffffffffffffff57ffef57affffff6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt94 : brun 11 (40) (0x1f63fffffffffffffffffffff57ffef57affffff6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (0, 0x1f63fffffffffffffffffffffabffef57affffffb6, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt95 : brun 11 (0) (0x1f63fffffffffffffffffffffabffef57affffffb6) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (2, 0x7dbfffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffd7abdffeaf) := by decide +kernel
private theorem bt96 : brun 11 (2) (0x7dbfffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffd7abdffeaf) = some (2, 0x7d3fffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffd7abdffcafffffffffffff) := by decide +kernel
private theorem bt97 : brun 11 (2) (0x7d3fffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffd7abdffcafffffffffffff) = some (10, 0x1f7000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffff5eaf7ff57ffffffffffffffff) := by decide +kernel
private theorem bt98 : brun 11 (10) (0x1f7000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffff5eaf7ff57ffffffffffffffff) = some (94, 0x7d8ffffffffffffffffffffffd5ffbd5ebffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db) := by decide +kernel
private theorem bt99 : brun 11 (94) (0x7d8ffffffffffffffffffffffd5ffbd5ebffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db) = some (33, 0x7d9ffffffffffffffffffffffeaff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffd7abd) := by decide +kernel
private theorem bt100 : brun 11 (33) (0x7d9ffffffffffffffffffffffeaff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffd7abd) = some (54, 0x1f47ffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffff5eaf7fabff) := by decide +kernel
private theorem bt101 : brun 11 (54) (0x1f47ffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffff5eaf7fabff) = some (1, 0x7dc0000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffffd7abdfea8000000000000000000) := by decide +kernel
private theorem bt102 : brun 11 (1) (0x7dc0000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffffd7abdfea8000000000000000000) = some (40, 0x7d8fffffffffffffffffffffffabfbd5ebfffffffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6d) := by decide +kernel
private theorem bt103 : brun 11 (40) (0x7d8fffffffffffffffffffffffabfbd5ebfffffffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6d) = some (2, 0x1f67ffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffe5eaf7eaf) := by decide +kernel
private theorem bt104 : brun 11 (2) (0x1f67ffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffe5eaf7eaf) = some (54, 0x7d1ffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffffd7abdf57fff) := by decide +kernel
private theorem bt105 : brun 11 (54) (0x7d1ffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffffd7abdf57fff) = some (1, 0x7dc00000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffd7abdf54000000000) := by decide +kernel
private theorem bt106 : brun 11 (1) (0x7dc00000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffd7abdf54000000000) = some (0, 0x7d8ffffffffffffffffffffffff57bd5ebffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6, 0xdb6db6db6db6d) := by decide +kernel
private theorem bt107 : brun 11 (0) (0x7d8ffffffffffffffffffffffff57bd5ebffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) (0xdb6db6db6db6d) = some (60, 0x7d9ffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffffd7abdd5ffffffffffffffffff) := by decide +kernel
private theorem bt108 : brun 11 (60) (0x7d9ffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffffd7abdd5ffffffffffffffffff) = some (2, 0x7d3fff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffffffd7abd95fffffffffffffffffffff) := by decide +kernel
private theorem bt109 : brun 11 (2) (0x7d3fff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffffffd7abd95fffffffffffffffffffff) = some (54, 0x1f63ffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffffff5eaf6affffff) := by decide +kernel
private theorem bt110 : brun 11 (54) (0x1f63ffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffffff5eaf6affffff) = some (94, 0x1f63ffffffffffffffffffffffffaaf57afffffffffb6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt111 : brun 11 (94) (0x1f63ffffffffffffffffffffffffaaf57afffffffffb6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (1, 0x1f800, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffffff5eaf5500000000000000000000000) := by decide +kernel
private theorem bt112 : brun 11 (1) (0x1f800) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffffff5eaf5500000000000000000000000) = some (15, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffffaf57aa800000000000000000000000067e0) := by decide +kernel
private theorem bt113 : brun 11 (15) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffffaf57aa800000000000000000000000067e0) = some (0, 0x1f9a3fffffffffffffffffffffffeabd5edffffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6, 0x36db6db6db6db6db6d) := by decide +kernel
private theorem bt114 : brun 11 (0) (0x1f9a3fffffffffffffffffffffffeabd5edffffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) (0x36db6db6db6db6db6d) = some (2, 0x1f9afffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffff6f57aaff) := by decide +kernel
private theorem bt115 : brun 11 (2) (0x1f9afffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffff6f57aaff) = some (75, 0x0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffeef57aafffffffffffffffffffffffff99f80) := by decide +kernel
private theorem bt116 : brun 11 (75) (0x0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffeef57aafffffffffffffffffffffffff99f80) = some (54, 0x1f9a3ffffffffffffffffffffffffaaf57bdffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt117 : brun 11 (54) (0x1f9a3ffffffffffffffffffffffffaaf57bdffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6) = some (55, 0x7e69ffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffffdef57aafffffffffffffffff) := by decide +kernel
private theorem bt118 : brun 11 (55) (0x7e69ffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffffdef57aafffffffffffffffff) = some (36, 0x7e63fffffffffffffffffffffffff55eaf, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffbe) := by decide +kernel
private theorem bt119 : brun 11 (36) (0x7e63fffffffffffffffffffffffff55eaf) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffffbe) = some (40, 0x7e68fffffffffffffffffffffffffaaf57bf7fffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt120 : brun 11 (40) (0x7e68fffffffffffffffffffffffffaaf57bf7fffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (55, 0x1f9a7ffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffff7ef57aaf) := by decide +kernel
private theorem bt121 : brun 11 (55) (0x1f9a7ffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffff7ef57aaf) = some (2, 0x7e63fffffffffffffffffffffffffd, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffff3fbd5ea) := by decide +kernel
private theorem bt122 : brun 11 (2) (0x7e63fffffffffffffffffffffffffd) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffff3fbd5ea) = some (54, 0x1f9a3fffffffffffffffffffffffffaaf57bfdfffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt123 : brun 11 (54) (0x1f9a3fffffffffffffffffffffffffaaf57bfdfffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (55, 0x7e69fffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffdfef57aafffffffffff) := by decide +kernel
private theorem bt124 : brun 11 (55) (0x7e69fffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffffdfef57aafffffffffff) = some (60, 0x7e63fffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffbfef57aafff) := by decide +kernel
private theorem bt125 : brun 11 (60) (0x7e63fffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffbfef57aafff) = some (54, 0x7e68ffffffffffffffffffffffffffaaf57bff7ffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt126 : brun 11 (54) (0x7e68ffffffffffffffffffffffffffaaf57bff7ffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6db6db6) = some (2, 0x1f9afffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffff7fef57aaffffffffffffffffff) := by decide +kernel
private theorem bt127 : brun 11 (2) (0x1f9afffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffffff7fef57aaffffffffffffffffff) = some (2, 0x1f99ffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffeffef57aafffffffffffffffffff) := by decide +kernel
private theorem bt128 : brun 11 (2) (0x1f99ffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffeffef57aafffffffffffffffffff) = some (0, 0x7e68ffffffffffffffffffffffffffeabd5efff7fffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6db6db6db6) := by decide +kernel
private theorem bt129 : brun 11 (0) (0x7e68ffffffffffffffffffffffffffeabd5efff7fffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6db6db6db6) = some (1, 0x7e680000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffdffef57aa80000000000000000000000) := by decide +kernel
private theorem bt130 : brun 11 (1) (0x7e680000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffffdffef57aa80000000000000000000000) = some (1, 0x1f9b, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffefffbd5eaa000000000000000000000000000) := by decide +kernel
private theorem bt131 : brun 11 (1) (0x1f9b) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffefffbd5eaa000000000000000000000000000) = some (0, 0x1f9a3ffffffffffffffffffffffffffeabd5efffdfffffdb6db6db6db6db6, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) := by decide +kernel
private theorem bt132 : brun 11 (0) (0x1f9a3ffffffffffffffffffffffffffeabd5efffdfffffdb6db6db6db6db6) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) = some (54, 0x1f987fffffffffffffffffffffffffff55eaf7, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffff7ff) := by decide +kernel
private theorem bt133 : brun 11 (54) (0x1f987fffffffffffffffffffffffffff55eaf7) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffff7ff) = some (54, 0x1f9a3fffffffffffffffffffffffffff55eaf7fff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffe) := by decide +kernel
private theorem bt134 : brun 11 (54) (0x1f9a3fffffffffffffffffffffffffff55eaf7fff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffe) = some (16, 0x7e69fffffffffffffffffffffffffffeabd5e, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffff7fff) := by decide +kernel
private theorem bt135 : brun 11 (16) (0x7e69fffffffffffffffffffffffffffeabd5e) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffff7fff) = some (60, 0x1f98fffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffbfffdeaf55fffffffffff) := by decide +kernel
private theorem bt136 : brun 11 (60) (0x1f98fffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffffbfffdeaf55fffffffffff) = some (0, 0x1f9a3fffffffffffffffffffffffffffd57abdffff7ffffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0x36) := by decide +kernel
private theorem bt137 : brun 11 (0) (0x1f9a3fffffffffffffffffffffffffffd57abdffff7ffffb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0x36) = some (1, 0x7e680000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffff7fffdeaf55000000000000000) := by decide +kernel
private theorem bt138 : brun 11 (1) (0x7e680000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffff7fffdeaf55000000000000000) = some (1, 0x7e6c00000000000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffeffffdeaf5500) := by decide +kernel
private theorem bt139 : brun 11 (1) (0x7e6c00000000000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffeffffdeaf5500) = some (64, 0x7e68ffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffdffff3d5eabffffffffffffffffff) := by decide +kernel
private theorem bt140 : brun 11 (64) (0x7e68ffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffdffff3d5eabffffffffffffffffff) = some (2, 0x7e63fffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffff3ffffbd5eabfffffffffffff) := by decide +kernel
private theorem bt141 : brun 11 (2) (0x7e63fffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffff3ffffbd5eabfffffffffffff) = some (54, 0x1f9a3ffffffffffffffffffffffffffffaaf57bffffdffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6, 0x36db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt142 : brun 11 (54) (0x1f9a3ffffffffffffffffffffffffffffaaf57bffffdffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) (0x36db6db6db6db6db6db6db6db6db6db) = some (75, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffdffffef57aa80000000000000000000000000000167e00) := by decide +kernel
private theorem bt143 : brun 11 (75) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfffdffffef57aa80000000000000000000000000000167e00) = some (1, 0x1f9b000000000000000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffefffffbd5eaa00000000000) := by decide +kernel
private theorem bt144 : brun 11 (1) (0x1f9b000000000000000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffefffffbd5eaa00000000000) = some (64, 0x1f9a3ffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffdffffe7abd57ffffffffffffffffffffff) := by decide +kernel
private theorem bt145 : brun 11 (64) (0x1f9a3ffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffdffffe7abd57ffffffffffffffffffffff) = some (3, 0x1f98fffffffffffffffffffffffffffffea, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfff3fffff7abd) := by decide +kernel
private theorem bt146 : brun 11 (3) (0x1f98fffffffffffffffffffffffffffffea) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfff3fffff7abd) = some (54, 0x1f9a3fffffffffffffffffffffffffffff55eaf7fffff7ffedb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6) := by decide +kernel
private theorem bt147 : brun 11 (54) (0x1f9a3fffffffffffffffffffffffffffff55eaf7fffff7ffedb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6) = some (10, 0x7e6800000000000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfff7fffff7abd57fff) := by decide +kernel
private theorem bt148 : brun 11 (10) (0x7e6800000000000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfff7fffff7abd57fff) = some (54, 0x1f9a3ffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffbfffffdeaf55fffffffffffffffffffffff) := by decide +kernel
private theorem bt149 : brun 11 (54) (0x1f9a3ffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6fffbfffffdeaf55fffffffffffffffffffffff) = some (55, 0x7e69fffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffdfffffef57aafff) := by decide +kernel
private theorem bt150 : brun 11 (55) (0x7e69fffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffdfffffef57aafff) = some (2, 0x7e67fffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffbfffffef57aafffffffffffffffffffff) := by decide +kernel
private theorem bt151 : brun 11 (2) (0x7e67fffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffbfffffef57aafffffffffffffffffffff) = some (0, 0x1f9a3fffffffffffffffffffffffffffffeabd5effffffdffdb6db6db6db6db6db6db6db6db6db6db6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt152 : brun 11 (0) (0x1f9a3fffffffffffffffffffffffffffffeabd5effffffdffdb6db6db6db6db6db6db6db6db6db6db6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (0, 0x1f987ffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbff3ffffff7abd57fffffffffffff) := by decide +kernel
private theorem bt153 : brun 11 (0) (0x1f987ffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbff3ffffff7abd57fffffffffffff) = some (54, 0x1f9a3ffffffffffffffffffffffffffffff55eaf7ffffff7fedb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt154 : brun 11 (54) (0x1f9a3ffffffffffffffffffffffffffffff55eaf7ffffff7fedb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (1, 0x1f9a0000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fdffffffdeaf55000000000000000000000000) := by decide +kernel
private theorem bt155 : brun 11 (1) (0x1f9a0000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fdffffffdeaf55000000000000000000000000) = some (10, 0x7e6c0000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfefffffff7abd57fffffffffffffffffffffff) := by decide +kernel
private theorem bt156 : brun 11 (10) (0x7e6c0000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfefffffff7abd57fffffffffffffffffffffff) = some (55, 0x7e69ffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfdffffffef57aafffff) := by decide +kernel
private theorem bt157 : brun 11 (55) (0x7e69ffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbfdffffffef57aafffff) = some (2, 0x7e67ffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fbffffffef57aafffffff) := by decide +kernel
private theorem bt158 : brun 11 (2) (0x7e67ffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fbffffffef57aafffffff) = some (0, 0x1f9a3ffffffffffffffffffffffffffffffeabd5efffffffdfdb6db6d, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt159 : brun 11 (0) (0x1f9a3ffffffffffffffffffffffffffffffeabd5efffffffdfdb6db6d) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6) = some (2, 0x1f98fffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbf3fffffff7abd57ffffffffffffff) := by decide +kernel
private theorem bt160 : brun 11 (2) (0x1f98fffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbf3fffffff7abd57ffffffffffffff) = some (0, 0x7e68fffffffffffffffffffffffffffffffd57abdfffffffdfb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6db6) := by decide +kernel
private theorem bt161 : brun 11 (0) (0x7e68fffffffffffffffffffffffffffffffd57abdfffffffdfb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6db6) = some (54, 0x7e61ffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6df7fffffff7abd57fffffffffffff) := by decide +kernel
private theorem bt162 : brun 11 (54) (0x7e61ffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6df7fffffff7abd57fffffffffffff) = some (54, 0x1f9a3fffffffffffffffffffffffffffffffaaf57bfffffffdf6db6db6db6db6db6db6db6db6db6db6db6, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt163 : brun 11 (54) (0x1f9a3fffffffffffffffffffffffffffffffaaf57bfffffffdf6db6db6db6db6db6db6db6db6db6db6db6) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (112, 0x7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbdfffffffef57aa80000000000000000000000000000000167) := by decide +kernel
private theorem bt164 : brun 11 (112) (0x7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbdfffffffef57aa80000000000000000000000000000000167) = some (10, 0x1f9b00000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6deffffffffbd5eabffffffffffffffffffffffff) := by decide +kernel
private theorem bt165 : brun 11 (10) (0x1f9b00000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6deffffffffbd5eabffffffffffffffffffffffff) = some (55, 0x1f9a7ffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ddffffffff7abd57fffffffffffffffffffffffff) := by decide +kernel
private theorem bt166 : brun 11 (55) (0x1f9a7ffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ddffffffff7abd57fffffffffffffffffffffffff) = some (35, 0x7e67fff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6effffffffdeaf5500000000000000000000000000000) := by decide +kernel
private theorem bt167 : brun 11 (35) (0x7e67fff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6effffffffdeaf5500000000000000000000000000000) = some (77, 0x7e, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffffff3d5eabffffffffffffffffffffffffffffffff96) := by decide +kernel
private theorem bt168 : brun 11 (77) (0x7e) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dffffffff3d5eabffffffffffffffffffffffffffffffff96) = some (60, 0x1f98fff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffffef57aaffffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt169 : brun 11 (60) (0x1f98fff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6ffffffffef57aaffffffffffffffffffffffffffffff) = some (94, 0x7e68ffffffffffffffffffffffffffffffffeabd5efffffffff5b6db6db6db6db6db6db6db, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) := by decide +kernel
private theorem bt170 : brun 11 (94) (0x7e68ffffffffffffffffffffffffffffffffeabd5efffffffff5b6db6db6db6db6db6db6db) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db) = some (2, 0x7e63fffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d8fffffffff7abd57fffffffff) := by decide +kernel
private theorem bt171 : brun 11 (2) (0x7e63fffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d8fffffffff7abd57fffffffff) = some (0, 0x7e73ffffffffffffffffffffffffffffffffeabd5efffffffffadb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d, 0xdb6db6db6db6db6db6db6db6db6db6db6db6) := by decide +kernel
private theorem bt172 : brun 11 (0) (0x7e73ffffffffffffffffffffffffffffffffeabd5efffffffffadb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d) (0xdb6db6db6db6db6db6db6db6db6db6db6db6) = some (54, 0x7e8ffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffffef57aaffffffffffff) := by decide +kernel
private theorem bt173 : brun 11 (54) (0x7e8ffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffffef57aaffffffffffff) = some (75, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffffdeaf55ffffffffffffffffffffffffffffffffff37e0) := by decide +kernel
private theorem bt174 : brun 11 (75) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffffdeaf55ffffffffffffffffffffffffffffffffff37e0) = some (54, 0x1fb0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffffffdeaf55ffffffffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt175 : brun 11 (54) (0x1fb0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffffffdeaf55ffffffffffffffffffffffffffffffffff) = some (137, 0x1fb, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffffffbd5eabffffffffffffffffffffffffffffffffffc) := by decide +kernel
private theorem bt176 : brun 11 (137) (0x1fb) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffffffbd5eabffffffffffffffffffffffffffffffffffc) = some (54, 0x1fb0fffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffffffef57aaffffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt177 : brun 11 (54) (0x1fb0fffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffffffef57aaffffffffffffffffffffffffffffff) = some (2, 0x7ecffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffffff7abd57fffffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt178 : brun 11 (2) (0x7ecffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffffff7abd57fffffffffffffffffffffffffffffff) = some (54, 0x1fb0ffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffffff7abd57fffffff) := by decide +kernel
private theorem bt179 : brun 11 (54) (0x1fb0ffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffffff7abd57fffffff) = some (1, 0x7ecffffffffffffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffbd5eab) := by decide +kernel
private theorem bt180 : brun 11 (1) (0x7ecffffffffffffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffffbd5eab) = some (0, 0x7ec3ffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffffe7abd57fffffffffffffffffffff) := by decide +kernel
private theorem bt181 : brun 11 (0) (0x7ec3ffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffffe7abd57fffffffffffffffffffff) = some (143, 0x1f, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffff7abd540000000000000000000000000000000000002d) := by decide +kernel
private theorem bt182 : brun 11 (143) (0x1f) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffff7abd540000000000000000000000000000000000002d) = some (2, 0x7ec7fffffffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffff3d5eabfffff) := by decide +kernel
private theorem bt183 : brun 11 (2) (0x7ec7fffffffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffff3d5eabfffff) = some (10, 0x7ed000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffef57aaffffffffffffffffffff) := by decide +kernel
private theorem bt184 : brun 11 (10) (0x7ed000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffef57aaffffffffffffffffffff) = some (2, 0x7ecffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffdeaf55ffffffffffffffffffffffffffff) := by decide +kernel
private theorem bt185 : brun 11 (2) (0x7ecffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ffffdeaf55ffffffffffffffffffffffffffff) = some (0, 0x1fb0fffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffcf57aafffffffffffffff) := by decide +kernel
private theorem bt186 : brun 11 (0) (0x1fb0fffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffcf57aafffffffffffffff) = some (1, 0x7ed0000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffef57aa80000000000000000000000000000000000) := by decide +kernel
private theorem bt187 : brun 11 (1) (0x7ed0000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fffef57aa80000000000000000000000000000000000) = some (55, 0x1fb1fffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fff7abd57fffffffffffffff) := by decide +kernel
private theorem bt188 : brun 11 (55) (0x1fb1fffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fff7abd57fffffffffffffff) = some (54, 0x1fb0ffffffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffdeaf55fffffff) := by decide +kernel
private theorem bt189 : brun 11 (54) (0x1fb0ffffffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffdeaf55fffffff) = some (143, 0x1f, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffbd5eaa0000000000000000000000000000000000000000d) := by decide +kernel
private theorem bt190 : brun 11 (143) (0x1f) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ffbd5eaa0000000000000000000000000000000000000000d) = some (55, 0x1fb1fffffffffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ff7abd57ffff) := by decide +kernel
private theorem bt191 : brun 11 (55) (0x1fb1fffffffffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7ff7abd57ffff) = some (54, 0x1fb0ffffffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fdeaf55ffffffff) := by decide +kernel
private theorem bt192 : brun 11 (54) (0x1fb0ffffffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fdeaf55ffffffff) = some (112, 0x7, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fef57aa80000000000000000000000000000000000000000b7) := by decide +kernel
private theorem bt193 : brun 11 (112) (0x7) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5fef57aa80000000000000000000000000000000000000000b7) = some (55, 0x1fb1fffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7f7abd57fffffffffffffffffffffffff) := by decide +kernel
private theorem bt194 : brun 11 (55) (0x1fb1fffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7f7abd57fffffffffffffffffffffffff) = some (0, 0x1fb0fffffffffffffffffffffffffffff, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7cf57aaffffffffffff) := by decide +kernel
private theorem bt195 : brun 11 (0) (0x1fb0fffffffffffffffffffffffffffff) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7cf57aaffffffffffff) = some (1, 0x7ed0000000000000000000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ef57aa80000000) := by decide +kernel
private theorem bt196 : brun 11 (1) (0x7ed0000000000000000000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ef57aa80000000) = some (2, 0x7ecffffffffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5deaf55ffffffffffffffff) := by decide +kernel
private theorem bt197 : brun 11 (2) (0x7ecffffffffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5deaf55ffffffffffffffff) = some (2, 0x7ec7fffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db53d5eabffffffffffffffffffff) := by decide +kernel
private theorem bt198 : brun 11 (2) (0x7ec7fffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db53d5eabffffffffffffffffffff) = some (97, 0x7ec3fffffffffffffffffffff, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd57ffffffffffffffffffff) := by decide +kernel
private theorem bt199 : brun 9 (97) (0x7ec3fffffffffffffffffffff) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd57ffffffffffffffffffff) = some (6, 0x20000000, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf5500000000000000000000000000000000000000) := by decide +kernel
private theorem bt200 : brun 8 (6) (0x20000000) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf5500000000000000000000000000000000000000) = some (1, 0x80000000000000000000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd540000000000000000000000000) := by decide +kernel
private theorem bt201 : brun 6 (1) (0x80000000000000000000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd540000000000000000000000000) = some (1, 0x8000, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd5400000000000000000000000000000000000000000) := by decide +kernel
private theorem bt202 : brun 5 (1) (0x8000) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd5400000000000000000000000000000000000000000) = some (75, 0x0, 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf550000000000000000000000000000000000000000000004) := by decide +kernel
private theorem bt203 : brun 1 (75) (0x0) (0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf550000000000000000000000000000000000000000000004) = some (75, 0x0, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd54000000000000000000000000000000000000000000001) := by decide +kernel
private theorem bt204 : brun 0 (75) (0x0) (0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd54000000000000000000000000000000000000000000001) = some (84, 0x1, 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabd5eaa000000000000000000000000000000000000000000000) := by decide +kernel

private theorem bootR_eq : ofL bootR = 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabd5eaa000000000000000000000000000000000000000000000 := by decide +kernel
theorem boot : Rt ((0, fun _ => 0) : Cn) (C 84 [true] bootR) := by
  have e0 : ((0, fun _ => 0) : Cn) = Nc 0 0 0 := by
    unfold Nc; congr 1; funext i; rcases i with n | n <;> simp [nt, bf]
  rw [e0]
  refine (brun_sound _ bt0).trans ?_
  refine (brun_sound _ bt1).trans ?_
  refine (brun_sound _ bt2).trans ?_
  refine (brun_sound _ bt3).trans ?_
  refine (brun_sound _ bt4).trans ?_
  refine (brun_sound _ bt5).trans ?_
  refine (brun_sound _ bt6).trans ?_
  refine (brun_sound _ bt7).trans ?_
  refine (brun_sound _ bt8).trans ?_
  refine (brun_sound _ bt9).trans ?_
  refine (brun_sound _ bt10).trans ?_
  refine (brun_sound _ bt11).trans ?_
  refine (brun_sound _ bt12).trans ?_
  refine (brun_sound _ bt13).trans ?_
  refine (brun_sound _ bt14).trans ?_
  refine (brun_sound _ bt15).trans ?_
  refine (brun_sound _ bt16).trans ?_
  refine (brun_sound _ bt17).trans ?_
  refine (brun_sound _ bt18).trans ?_
  refine (brun_sound _ bt19).trans ?_
  refine (brun_sound _ bt20).trans ?_
  refine (brun_sound _ bt21).trans ?_
  refine (brun_sound _ bt22).trans ?_
  refine (brun_sound _ bt23).trans ?_
  refine (brun_sound _ bt24).trans ?_
  refine (brun_sound _ bt25).trans ?_
  refine (brun_sound _ bt26).trans ?_
  refine (brun_sound _ bt27).trans ?_
  refine (brun_sound _ bt28).trans ?_
  refine (brun_sound _ bt29).trans ?_
  refine (brun_sound _ bt30).trans ?_
  refine (brun_sound _ bt31).trans ?_
  refine (brun_sound _ bt32).trans ?_
  refine (brun_sound _ bt33).trans ?_
  refine (brun_sound _ bt34).trans ?_
  refine (brun_sound _ bt35).trans ?_
  refine (brun_sound _ bt36).trans ?_
  refine (brun_sound _ bt37).trans ?_
  refine (brun_sound _ bt38).trans ?_
  refine (brun_sound _ bt39).trans ?_
  refine (brun_sound _ bt40).trans ?_
  refine (brun_sound _ bt41).trans ?_
  refine (brun_sound _ bt42).trans ?_
  refine (brun_sound _ bt43).trans ?_
  refine (brun_sound _ bt44).trans ?_
  refine (brun_sound _ bt45).trans ?_
  refine (brun_sound _ bt46).trans ?_
  refine (brun_sound _ bt47).trans ?_
  refine (brun_sound _ bt48).trans ?_
  refine (brun_sound _ bt49).trans ?_
  refine (brun_sound _ bt50).trans ?_
  refine (brun_sound _ bt51).trans ?_
  refine (brun_sound _ bt52).trans ?_
  refine (brun_sound _ bt53).trans ?_
  refine (brun_sound _ bt54).trans ?_
  refine (brun_sound _ bt55).trans ?_
  refine (brun_sound _ bt56).trans ?_
  refine (brun_sound _ bt57).trans ?_
  refine (brun_sound _ bt58).trans ?_
  refine (brun_sound _ bt59).trans ?_
  refine (brun_sound _ bt60).trans ?_
  refine (brun_sound _ bt61).trans ?_
  refine (brun_sound _ bt62).trans ?_
  refine (brun_sound _ bt63).trans ?_
  refine (brun_sound _ bt64).trans ?_
  refine (brun_sound _ bt65).trans ?_
  refine (brun_sound _ bt66).trans ?_
  refine (brun_sound _ bt67).trans ?_
  refine (brun_sound _ bt68).trans ?_
  refine (brun_sound _ bt69).trans ?_
  refine (brun_sound _ bt70).trans ?_
  refine (brun_sound _ bt71).trans ?_
  refine (brun_sound _ bt72).trans ?_
  refine (brun_sound _ bt73).trans ?_
  refine (brun_sound _ bt74).trans ?_
  refine (brun_sound _ bt75).trans ?_
  refine (brun_sound _ bt76).trans ?_
  refine (brun_sound _ bt77).trans ?_
  refine (brun_sound _ bt78).trans ?_
  refine (brun_sound _ bt79).trans ?_
  refine (brun_sound _ bt80).trans ?_
  refine (brun_sound _ bt81).trans ?_
  refine (brun_sound _ bt82).trans ?_
  refine (brun_sound _ bt83).trans ?_
  refine (brun_sound _ bt84).trans ?_
  refine (brun_sound _ bt85).trans ?_
  refine (brun_sound _ bt86).trans ?_
  refine (brun_sound _ bt87).trans ?_
  refine (brun_sound _ bt88).trans ?_
  refine (brun_sound _ bt89).trans ?_
  refine (brun_sound _ bt90).trans ?_
  refine (brun_sound _ bt91).trans ?_
  refine (brun_sound _ bt92).trans ?_
  refine (brun_sound _ bt93).trans ?_
  refine (brun_sound _ bt94).trans ?_
  refine (brun_sound _ bt95).trans ?_
  refine (brun_sound _ bt96).trans ?_
  refine (brun_sound _ bt97).trans ?_
  refine (brun_sound _ bt98).trans ?_
  refine (brun_sound _ bt99).trans ?_
  refine (brun_sound _ bt100).trans ?_
  refine (brun_sound _ bt101).trans ?_
  refine (brun_sound _ bt102).trans ?_
  refine (brun_sound _ bt103).trans ?_
  refine (brun_sound _ bt104).trans ?_
  refine (brun_sound _ bt105).trans ?_
  refine (brun_sound _ bt106).trans ?_
  refine (brun_sound _ bt107).trans ?_
  refine (brun_sound _ bt108).trans ?_
  refine (brun_sound _ bt109).trans ?_
  refine (brun_sound _ bt110).trans ?_
  refine (brun_sound _ bt111).trans ?_
  refine (brun_sound _ bt112).trans ?_
  refine (brun_sound _ bt113).trans ?_
  refine (brun_sound _ bt114).trans ?_
  refine (brun_sound _ bt115).trans ?_
  refine (brun_sound _ bt116).trans ?_
  refine (brun_sound _ bt117).trans ?_
  refine (brun_sound _ bt118).trans ?_
  refine (brun_sound _ bt119).trans ?_
  refine (brun_sound _ bt120).trans ?_
  refine (brun_sound _ bt121).trans ?_
  refine (brun_sound _ bt122).trans ?_
  refine (brun_sound _ bt123).trans ?_
  refine (brun_sound _ bt124).trans ?_
  refine (brun_sound _ bt125).trans ?_
  refine (brun_sound _ bt126).trans ?_
  refine (brun_sound _ bt127).trans ?_
  refine (brun_sound _ bt128).trans ?_
  refine (brun_sound _ bt129).trans ?_
  refine (brun_sound _ bt130).trans ?_
  refine (brun_sound _ bt131).trans ?_
  refine (brun_sound _ bt132).trans ?_
  refine (brun_sound _ bt133).trans ?_
  refine (brun_sound _ bt134).trans ?_
  refine (brun_sound _ bt135).trans ?_
  refine (brun_sound _ bt136).trans ?_
  refine (brun_sound _ bt137).trans ?_
  refine (brun_sound _ bt138).trans ?_
  refine (brun_sound _ bt139).trans ?_
  refine (brun_sound _ bt140).trans ?_
  refine (brun_sound _ bt141).trans ?_
  refine (brun_sound _ bt142).trans ?_
  refine (brun_sound _ bt143).trans ?_
  refine (brun_sound _ bt144).trans ?_
  refine (brun_sound _ bt145).trans ?_
  refine (brun_sound _ bt146).trans ?_
  refine (brun_sound _ bt147).trans ?_
  refine (brun_sound _ bt148).trans ?_
  refine (brun_sound _ bt149).trans ?_
  refine (brun_sound _ bt150).trans ?_
  refine (brun_sound _ bt151).trans ?_
  refine (brun_sound _ bt152).trans ?_
  refine (brun_sound _ bt153).trans ?_
  refine (brun_sound _ bt154).trans ?_
  refine (brun_sound _ bt155).trans ?_
  refine (brun_sound _ bt156).trans ?_
  refine (brun_sound _ bt157).trans ?_
  refine (brun_sound _ bt158).trans ?_
  refine (brun_sound _ bt159).trans ?_
  refine (brun_sound _ bt160).trans ?_
  refine (brun_sound _ bt161).trans ?_
  refine (brun_sound _ bt162).trans ?_
  refine (brun_sound _ bt163).trans ?_
  refine (brun_sound _ bt164).trans ?_
  refine (brun_sound _ bt165).trans ?_
  refine (brun_sound _ bt166).trans ?_
  refine (brun_sound _ bt167).trans ?_
  refine (brun_sound _ bt168).trans ?_
  refine (brun_sound _ bt169).trans ?_
  refine (brun_sound _ bt170).trans ?_
  refine (brun_sound _ bt171).trans ?_
  refine (brun_sound _ bt172).trans ?_
  refine (brun_sound _ bt173).trans ?_
  refine (brun_sound _ bt174).trans ?_
  refine (brun_sound _ bt175).trans ?_
  refine (brun_sound _ bt176).trans ?_
  refine (brun_sound _ bt177).trans ?_
  refine (brun_sound _ bt178).trans ?_
  refine (brun_sound _ bt179).trans ?_
  refine (brun_sound _ bt180).trans ?_
  refine (brun_sound _ bt181).trans ?_
  refine (brun_sound _ bt182).trans ?_
  refine (brun_sound _ bt183).trans ?_
  refine (brun_sound _ bt184).trans ?_
  refine (brun_sound _ bt185).trans ?_
  refine (brun_sound _ bt186).trans ?_
  refine (brun_sound _ bt187).trans ?_
  refine (brun_sound _ bt188).trans ?_
  refine (brun_sound _ bt189).trans ?_
  refine (brun_sound _ bt190).trans ?_
  refine (brun_sound _ bt191).trans ?_
  refine (brun_sound _ bt192).trans ?_
  refine (brun_sound _ bt193).trans ?_
  refine (brun_sound _ bt194).trans ?_
  refine (brun_sound _ bt195).trans ?_
  refine (brun_sound _ bt196).trans ?_
  refine (brun_sound _ bt197).trans ?_
  refine (brun_sound _ bt198).trans ?_
  refine (brun_sound _ bt199).trans ?_
  refine (brun_sound _ bt200).trans ?_
  refine (brun_sound _ bt201).trans ?_
  refine (brun_sound _ bt202).trans ?_
  refine (brun_sound _ bt203).trans ?_
  refine (brun_sound _ bt204).trans ?_
  rw [← Nc_ofL, bootR_eq]
  exact .refl

end K230
end TB

section T8
namespace K230
open Relation

def Gs (n : ℕ) : Prop := ∀ k, Good (unP ((fun z => (unP z).2)^[k] n)).1
theorem Gs_hd {n} (h : Gs n) : Good (unP n).1 := h 0
theorem Gs_tl {n} (h : Gs n) : Gs (unP n).2 := fun k => h (k + 1)
theorem Gs_P {a b} (h : Good a) (k : Gs b) : Gs (P a b) := by
  intro j
  cases j with
  | zero => simpa [unP_P'] using h
  | succ j => simpa [unP_P', Function.iterate_succ_apply] using k j
theorem Gs_0 : Gs 0 := by
  intro k
  have : (fun z => (unP z).2)^[k] 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [this]; exact good0

def Inv (m : S) : Prop := m.s1 = 0 ∧ m.s2 = 0 ∧ m.ac = 0 ∧ Good m.tw ∧ Good m.p2 ∧ Gs m.ws
def Ok (e : E) (m : S) : Prop := ∃ x m', (x = .n ∨ x = .b 1) ∧ Sem e m x m' ∧ Inv m'

theorem Ok.cdr {n a b m m1} (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem a m .n m1) (k : Ok b m1) :
    Ok (.N n) m := by
  obtain ⟨x, m2, rfl | rfl, h1, h2⟩ := k
  · exact ⟨_, m2, .inl rfl, cdr_n ha hb h h1, h2⟩
  · exact ⟨_, m2, .inr rfl, cdr_b 0 ha hb h h1, h2⟩

theorem n5 : ∀ (k : ℕ) (m : S), m.s1 = k → Sem (.N 5) m .n { m with np := m.np + k + 1, s1 := 0 } := by
  intro k
  induction k with
  | zero =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h; subst h
    have := cdr_n (show (nd 5).1 = _ from rfl) (show (nd 5).2 = _ from rfl) (sem_I 0 ⟨a0, a1, a2, a3, a4, a5, 0, a7, a8⟩) (car_b1 (show (nd 4).1 = _ from rfl) (sem_D0 6 _ rfl))
    simpa [S.inc] using this
  | succ k ih =>
    rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    simp only at h; subst h
    have h1 := cdr_l (show (nd 5).1 = _ from rfl) (show (nd 5).2 = _ from rfl) (sem_I 0 ⟨a0, a1, a2, a3, a4, a5, k + 1, a7, a8⟩)
      (cdr_c 0 (show (nd 4).1 = _ from rfl) (show (nd 4).2 = _ from rfl) (sem_D 6 _ (by simp [S.get, S.inc])) (sem_K 2 _)) (ih _ (by simp [S.dec, S.inc]))
    have e : a0 + 1 + k + 1 = a0 + (k + 1) + 1 := by omega
    simpa [S.dec, S.inc, e] using h1
theorem n7 (m : S) (h : m.s1 = 0) : ∃ x y, Sem (.N 7) m .n { m with np := x, pl := y } := by
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only at h; subst h
  cases a8 with
  | zero =>
    have h1 := cdr_n (show (nd 7).1 = _ from rfl) (show (nd 7).2 = _ from rfl) (car_b1 (show (nd 0).1 = _ from rfl) (sem_D0 8 ⟨a0, a1, a2, a3, a4, a5, 0, a7, 0⟩ rfl))
      (cdr_n (show (nd 6).1 = _ from rfl) (show (nd 6).2 = _ from rfl) (n3 _) (n5 _ _ rfl))
    exact ⟨_, _, by simpa using h1⟩
  | succ y =>
    have h1 := car_b1 (show (nd 7).1 = _ from rfl) (cdr_b 0 (show (nd 0).1 = _ from rfl) (show (nd 0).2 = _ from rfl) (sem_D 8 ⟨a0, a1, a2, a3, a4, a5, 0, a7, y + 1⟩ (by simp [S.get]))
      (sem_B 1 _))
    exact ⟨a0, y, by simpa [S.dec] using h1⟩

theorem ok184 (m : S) (h : Inv m) : Ok (.N 184) m := by
  rcases m with ⟨a0, t, w, a3, a, b, a6, a7, a8⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6; subst h1; subst h2; subst h3
  have k1 := cdr_n (show (nd 182).1 = _ from rfl) (show (nd 182).2 = _ from rfl) (c68 ⟨a0, t, w, 0, a, b, 0, 0, a8⟩ rfl rfl).1 (n24 _)
  simp only [f68, f67, f38, f41, f56, unP_P', Nat.zero_add] at k1
  by_cases hh : 4 * P t a = b
  · have k2 := cdr_n (show (nd 183).1 = _ from rfl) (show (nd 183).2 = _ from rfl) (eq157 ⟨a0, 0, w, 0, a, b, 4 * P t a, 0, a8⟩ hh) (c67 ⟨a0, 0, w, 0, a, 0, 0, 0, a8⟩ rfl rfl).1
    refine ⟨_, _, .inl rfl, cdr_n (show (nd 184).1 = _ from rfl) (show (nd 184).2 = _ from rfl) k1 k2, rfl, rfl, rfl, ?_, good0, ?_⟩
    · subst hh; simpa [f67, f38, f41] using good_mp h5 h4
    · simpa [f67, f38, f41] using Gs_P good0 h6
  · exact ⟨_, _, .inl rfl, cdr_n (show (nd 184).1 = _ from rfl) (show (nd 184).2 = _ from rfl) k1 (car_b1 (n := 183) (show (nd 183).1 = _ from rfl) (ne157 ⟨a0, 0, w, 0, a, b, 4 * P t a, 0, a8⟩ hh)), rfl, rfl, rfl, good0, good0, h6⟩

set_option maxRecDepth 100000 in
theorem ax (n0 T W c a b L : ℕ) (h4 : Good T) (h5 : Good b) (h6 : Gs W) :
    Inv (f169 ⟨n0, T, W, c, a, b, 0, 0, L⟩) := by
  simp only [f169, f168, f167, f166, f165, f164, f149, f148, f147, f146, f144, f143, f142, f141, f140, f139, f138, f137, f136, f135, f134, f133, f132, f131, f130, f129, f128, f127, f126, f125, f124, f123, f122, f121, f120, f119, f118, f117, f116, f115, f114, f113, f112, f111, f110, f109, f108, f107, f106, f105, f104, f103, f102, f101, f100, f99, f98, f97, f96, f95, f94, f93, f92, f91, f90, f89, f88, f87, f86, f85, f84, f83, f82, f81, f80, f79, f78, f77, f76, f75, f74, f73, f72, f71, f70, f69, f68, f67, f66, f65, f63, f62, f58, f57, f48, f47, f46, fI, f51, f38, f41, f45, f61, f56, f59, f64, f145, f163, unP_P', Nat.zero_add]
  refine ⟨rfl, rfl, rfl, ?_, good0, ?_⟩
  · dsimp only
    split
    · exact good0
    · rename_i hn
      rw [not_or] at hn
      exact good_and (kpart _ _ _ hn.2 hn.1) (vac _ _ _ hn.2 hn.1)
  · exact Gs_P (r1 _ _) (Gs_P (r2 _ _ _) (Gs_P (r3 _ _ _) (Gs_P (r4 _ _ _) (Gs_P (r5 _ _ _)
      (Gs_P (r6 _ _) (Gs_P (r7 _ _ _) (Gs_P (r8 _ _ _ _) (Gs_P (good_gen _ h5) (Gs_P h4 h6)))))))))

theorem ok185 (m : S) (h1 : m.s1 = 0) (h2 : m.s2 = 0) (h4 : Good m.tw) (h5 : Good m.p2) (h6 : Gs m.ws) :
    Ok (.N 185) m := by
  rcases m with ⟨a0, t, w, c, a, b, a6, a7, a8⟩
  simp only at h1 h2 h4 h5 h6; subst h1; subst h2
  match c with
  | 0 =>
    exact Ok.cdr (show (nd 185).1 = _ from rfl) (show (nd 185).2 = _ from rfl) (car_b1 (show (nd 181).1 = _ from rfl) (sem_D0 3 _ rfl)) (ok184 _ ⟨rfl, rfl, rfl, h4, h5, h6⟩)
  | 1 =>
    have k1 := cdr_n (show (nd 179).1 = _ from rfl) (show (nd 179).2 = _ from rfl) (car_b1 (show (nd 178).1 = _ from rfl) (sem_D0 3 ⟨a0, t, w, 0, a, b, 0, 0, a8⟩ rfl)) (c46 _ rfl rfl).1
    have k2 := car_b1 (show (nd 185).1 = _ from rfl) (cdr_b 0 (show (nd 181).1 = _ from rfl) (show (nd 181).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, 1, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 180).1 = _ from rfl) (show (nd 180).2 = _ from rfl) k1 (sem_B 1 _)))
    refine ⟨_, _, .inl rfl, k2, rfl, rfl, rfl, ?_, h5, ?_⟩
    · simpa [f46, f45, f38] using h5
    · simpa [f46, f45, f38] using Gs_P h4 h6
  | 2 =>
    have hb : b ≠ 1 := fun h => ngood1 (h ▸ h5)
    have k1 := cdr_n (show (nd 174).1 = _ from rfl) (show (nd 174).2 = _ from rfl) (car_b1 (show (nd 172).1 = _ from rfl) (ne157 ⟨a0, t, w, 0, a, b, 1, 0, a8⟩ (Ne.symm hb)))
      (c173 _ rfl rfl).1
    have k2 := cdr_n (show (nd 176).1 = _ from rfl) (show (nd 176).2 = _ from rfl) (car_b1 (show (nd 171).1 = _ from rfl) (sem_D0 3 ⟨a0, t, w, 0, a, b, 0, 0, a8⟩ rfl))
      (cdr_n (show (nd 175).1 = _ from rfl) (show (nd 175).2 = _ from rfl) (sem_I 6 _) k1)
    have k3 := car_b1 (show (nd 179).1 = _ from rfl) (cdr_b 0 (show (nd 178).1 = _ from rfl) (show (nd 178).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, 1, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 177).1 = _ from rfl) (show (nd 177).2 = _ from rfl) k2 (sem_B 1 _)))
    have k4 := car_b1 (show (nd 185).1 = _ from rfl) (cdr_b 0 (show (nd 181).1 = _ from rfl) (show (nd 181).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, 2, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 180).1 = _ from rfl) (show (nd 180).2 = _ from rfl) k3 (sem_B 1 _)))
    refine ⟨_, _, .inl rfl, k4, rfl, rfl, rfl, h4, ?_, ?_⟩
    · simpa [f173] using Gs_hd h6
    · simpa [f173] using Gs_tl h6
  | c + 3 =>
    have k2 := car_b1 (show (nd 176).1 = _ from rfl) (cdr_b 0 (show (nd 171).1 = _ from rfl) (show (nd 171).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, c + 1, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 170).1 = _ from rfl) (show (nd 170).2 = _ from rfl) (t169 _ rfl rfl) (sem_B 1 _)))
    have k3 := car_b1 (show (nd 179).1 = _ from rfl) (cdr_b 0 (show (nd 178).1 = _ from rfl) (show (nd 178).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, c + 2, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 177).1 = _ from rfl) (show (nd 177).2 = _ from rfl) k2 (sem_B 1 _)))
    have k4 := car_b1 (show (nd 185).1 = _ from rfl) (cdr_b 0 (show (nd 181).1 = _ from rfl) (show (nd 181).2 = _ from rfl) (sem_D 3 ⟨a0, t, w, c + 3, a, b, 0, 0, a8⟩ (by simp [S.get]))
      (cdr_b 0 (show (nd 180).1 = _ from rfl) (show (nd 180).2 = _ from rfl) k3 (sem_B 1 _)))
    exact ⟨_, _, .inl rfl, k4, ax _ _ _ _ _ _ _ h4 h5 h6⟩

theorem ok188 (m : S) (h : Inv m) : Ok (.N 188) m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨x, y, h7⟩ := n7 m h1
  refine Ok.cdr (show (nd 188).1 = _ from rfl) (show (nd 188).2 = _ from rfl) h7 (Ok.cdr (show (nd 187).1 = _ from rfl) (show (nd 187).2 = _ from rfl) (c20 { m with np := x, pl := y } h1 h2).1 (Ok.cdr (show (nd 186).1 = _ from rfl) (show (nd 186).2 = _ from rfl) (c23 (f20 { m with np := x, pl := y }) h1 h2).1 ?_))
  exact ok185 _ h1 h2 h4 h5 h6

def Live (c : Cn) : Prop := ∃ c' m, Rt c c' ∧ St [] m c' ∧ Inv m
theorem live_step {c} (h : Live c) : ∃ d, stp c = some d ∧ Live d := by
  obtain ⟨c', m, h1, h2, h3⟩ := h
  rcases ReflTransGen.cases_head h1 with rfl | ⟨d, h4, h5⟩
  · obtain ⟨x, m', hx, h6, h7⟩ := ok188 m h3
    obtain ⟨c'', h8, h9⟩ := h6 [] W.root c h2
    have e : ex x [] = [] := by rcases hx with rfl | rfl <;> rfl
    rw [e] at h9
    obtain ⟨d, h10, h11⟩ := TransGen.head'_iff.1 h8
    exact ⟨d, h10, c'', m', h11, h9, h7⟩
  · exact ⟨d, h4, c', m, h5, h2, h3⟩
theorem live0 : Live (0, fun _ => 0) := by
  refine ⟨_, ⟨3, 0, 0, 0, 3, 0, 0, 0, 0⟩, boot, ⟨181, List.replicate 167 1, by simp, by simp, ?_⟩,
    rfl, rfl, rfl, good0, good0, Gs_0⟩
  rfl
theorem nohalt (k : ℕ) : ∃ d, (fun c => Option.bind c stp)^[k] (some (0, fun _ => 0)) = some d ∧ Live d := by
  induction k with
  | zero => exact ⟨_, rfl, live0⟩
  | succ k ih =>
    obtain ⟨d, h1, h2⟩ := ih
    obtain ⟨d', h3, h4⟩ := live_step h2
    exact ⟨d', by rw [Function.iterate_succ_apply', h1]; exact h3, h4⟩
theorem nohalt' (h : ∃ k : ℕ, (fun c => Option.bind c stp)^[k + 1] (some (0, fun _ => 0)) = none) : False := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨d, h1, _⟩ := nohalt (k + 1)
  rw [hk] at h1; cases h1

end K230
end T8

end C14External

namespace C14External

-- The native tape equivalence is adapted from the cited sibling proof.
open Turing BusyBeaver

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H4.lean#L9-L11 (via LTS Wiki)
private def label : Option (Fin 230) → Fin 231
  | none => 230
  | some q => q.castSucc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H4.lean#L13-L14 (via LTS Wiki)
private def encode (c : Cfg (Fin 2) (Fin 230)) : Fin 231 × (ℤ → Fin 2) :=
  (label c.q, c.tape.nth)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H4.lean#L16-L54 (via LTS Wiki)
lemma sim :
  ∀ table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir,
    let M : Machine (Fin 2) (Fin 230) := fun q b =>
      let (target, written, dir) := table q b
      some ((if h : target.val < 230 then some ⟨target.val, h⟩ else none), .write written dir)
    let step : (Fin 231 × (ℤ → Fin 2)) → Option (Fin 231 × (ℤ → Fin 2)) := fun c =>
      if h : c.1.val < 230 then
        let (target, written, dir) := table ⟨c.1.val, h⟩ (c.2 0)
        let offset : ℤ := match dir with | .left => -1 | .right => 1
        some (target, fun i => Function.update c.2 0 written (i + offset))
      else none
    M.IsHalting ↔ ∃ k : ℕ, (fun c => Option.bind c step)^[k + 1] (some (0, fun _ => 0)) = none := by
  intro table M step
  have recover (q : Fin 231) :
      label (if h : q.val < 230 then some ⟨q.val, h⟩ else none) = q := by
    split
    · rfl
    · apply Fin.ext
      change 230 = q.val
      omega
  have sim (c : Cfg (Fin 2) (Fin 230)) : (M.step c).map encode = step (encode c) := by
    rcases c with ⟨_ | q, t⟩
    · rfl
    simp only [Machine.step, M, step, encode, label, Fin.val_castSucc, dif_pos q.isLt,
      Fin.eta, Tape.nth_zero]
    generalize table q t.head = v
    obtain ⟨u, b, d⟩ := v
    simp only [Option.map_some, encode, recover, Option.some.injEq, Prod.mk.injEq, true_and]
    funext i
    cases d <;> simp [Tape.move_left_nth, Tape.move_right_nth, Tape.write_nth,
      Function.update_apply, sub_eq_add_neg]
  have run (n : ℕ) : (M.multiStep (Machine.init []) n).map encode =
      (fun c => Option.bind c step)^[n] (some (0, fun _ => 0)) := by
    induction n with
    | zero =>
      suffices (Tape.mk₁ ([] : List (Fin 2))).nth = fun _ => 0 by
        exact congrArg (fun f => some ((0 : Fin 231), f)) this
      funext i
      match i with
      | .ofNat 0 => rfl
      | .ofNat (n+1) | .negSucc n =>
        change (ListBlank.mk ([] : List (Fin 2))).nth n = 0
        simp [ListBlank.nth_mk]
    | succ n ih =>
      rw [Machine.multiStep_succ, Function.iterate_succ', Function.comp_apply, ← ih]
      cases M.multiStep (Machine.init []) n with
      | none => rfl
      | some c => exact sim c
  rw [Machine.isHalting_iff_exists_haltsAt]
  exact exists_congr fun n => by rw [← run, Option.map_eq_none_iff]; rfl

def table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir := fun q b =>
    let w := ((0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b : ℕ) >>> (10 * (2 * q.val + b.val))) % 1024
    (Fin.ofNat 231 (w / 4), Fin.ofNat 2 (w / 2), if w % 2 = 0 then .left else .right)

def machine : Machine (Fin 2) (Fin 230) := fun q b =>
      let (target, written, dir) := table q b
      some ((if h : target.val < 230 then some ⟨target.val, h⟩ else none), .write written dir)

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

lemma safe : ¬machine.IsHalting := fun h => K230.nohalt' ((sim table).mp h)

end C14External

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H1.lean (via LTS Wiki)

-- Step Constant14.c14_upper_bound.R1.H1: hypothesis H1 of reduction Constant14.c14_upper_bound.R1
-- Credit: @Narden91
-- Credit: @nijv (semantic faithfulness of Constant14.halts in ZFSet.{0} from proofs/Constant14.c14_ge_4.R1.H3.lean)
-- Credit: @mucoucah (Tarski semantics exTv/exEv combinators from reductions/Constant14.c14_ge_4.R1.lean)

/-
# Proof of `Constant14.c14_upper_bound.R1.H1`

We prove semantic faithfulness of `Constant14.halts M` in the standard model `ZFSet.{0}`:
for any truth valuation `tr` satisfying the ten Tarski clauses of
`OMA.R_Constant14_c14_upper_bound_R1.H1` on `ZFSet.{0}` and any non-halting two-symbol
Turing machine `M`, `¬ tr 0 Fin.elim0 (Constant14.halts M)`.

The proof adapts `@mucoucah`'s Tarski valuation combinators and `@nijv`'s semantic evaluation
of `Constant14.halts` in `ZFSet.{0}` to the explicit-arity Tarski signature of
`Constant14.c14_upper_bound.R1.H1`.
-/

namespace C14UpperH1Proof

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver
open scoped Classical

/- ## Section 0: Canonical Tarski Semantics on `ZFSet.{0}` -/

/-- Term evaluation in `ZFSet` (there are no function symbols). -/
private lemma exTv : ∃ tv : ∀ {ξ : Type} {n : ℕ}, (Fin n → ZFSet.{0}) → (ξ → ZFSet.{0}) →
      Semiterm ℒₛₑₜ ξ n → ZFSet.{0},
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {_} {_} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A Tarski truth predicate for the structure `ZFSet`, for formulas with free variables in any
type `ξ : Type`. Obtained by recursion on formulas; used below through `exEv.choose`. -/
private lemma exEv : ∃ ev : ∀ {ξ : Type} {n : ℕ}, (Fin n → ZFSet.{0}) → (ξ → ZFSet.{0}) →
      Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}),
      (ev e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}),
      (ev e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) = exTv.choose e ε (v 1))) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        exTv.choose e ε (v 0) ∈ exTv.choose e ε (v 1))) ∧
    (∀ {ξ : Type} {n k : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (r : (ℒₛₑₜ).Rel k)
      (v : Fin k → Semiterm ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.nrel r v) ↔ ¬ ev e ε (Semiformula.rel r v))) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.and φ ψ) ↔ ev e ε φ ∧ ev e ε ψ)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.or φ ψ) ↔ ev e ε φ ∨ ev e ε ψ)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      (ev e ε (Semiformula.all φ) ↔ ∀ d, ev (Matrix.vecCons d e) ε φ)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      (ev e ε (Semiformula.exs φ) ↔ ∃ d, ev (Matrix.vecCons d e) ε φ)) :=
  ⟨fun {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → ZFSet.{0}) → Prop)
        (fun {_} _ => True)
        (fun {_} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => exTv.choose e' ε (w 0) ∈ exTv.choose e' ε (w 1)) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => exTv.choose e' ε (w 0) ∈ exTv.choose e' ε (w 1)) k r v)
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {_} _ ih e' => ∀ d, ih (Matrix.vecCons d e'))
        (fun {_} _ ih e' => ∃ d, ih (Matrix.vecCons d e'))
        n φ e,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

private lemma tv_bvar {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i : Semiterm ℒₛₑₜ ξ n) = e i := exTv.choose_spec.1 e ε i

private lemma tv_fvar {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x : Semiterm ℒₛₑₜ ξ n) = ε x := exTv.choose_spec.2 e ε x

private lemma ev_verum_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) :
    exEv.choose e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 e ε

private lemma ev_falsum_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) :
    exEv.choose e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False :=
  exEv.choose_spec.2.1 e ε

private lemma ev_rel_eq_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := exEv.choose_spec.2.2.1 e ε v

private lemma ev_rel_mem_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      exTv.choose e ε (v 0) ∈ exTv.choose e ε (v 1) := exEv.choose_spec.2.2.2.1 e ε v

private lemma ev_nrel_c {ξ : Type} {n k : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.nrel r v) ↔ ¬ exEv.choose e ε (Semiformula.rel r v) :=
  exEv.choose_spec.2.2.2.2.1 e ε r v

private lemma ev_and_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.and φ ψ) ↔ exEv.choose e ε φ ∧ exEv.choose e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.1 e ε φ ψ

private lemma ev_or_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.or φ ψ) ↔ exEv.choose e ε φ ∨ exEv.choose e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 e ε φ ψ

private lemma ev_all_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.all φ) ↔ ∀ d, exEv.choose (Matrix.vecCons d e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 e ε φ

private lemma ev_exs_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.exs φ) ↔ ∃ d, exEv.choose (Matrix.vecCons d e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2 e ε φ

private lemma ev_congr {ξ : Type} {n : ℕ} {e e' : Fin n → ZFSet.{0}} {ε ε' : ξ → ZFSet.{0}}
    (φ : Semiformula ℒₛₑₜ ξ n) (h1 : e = e') (h2 : ε = ε') :
    exEv.choose e ε φ ↔ exEv.choose e' ε' φ := by
  subst h1 h2
  exact Iff.rfl

private lemma ev_neg {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.neg φ) ↔ ¬ exEv.choose e ε φ := by
  induction φ with
  | verum => simp [Semiformula.neg, ev_verum_c, ev_falsum_c]
  | falsum => simp [Semiformula.neg, ev_verum_c, ev_falsum_c]
  | rel r v => simp [Semiformula.neg, ev_nrel_c]
  | nrel r v => simp [Semiformula.neg, ev_nrel_c]
  | and φ ψ ih1 ih2 => simp only [Semiformula.neg, ev_and_c, ev_or_c, ih1, ih2]; tauto
  | or φ ψ ih1 ih2 => simp only [Semiformula.neg, ev_and_c, ev_or_c, ih1, ih2]; tauto
  | all φ ih => simp only [Semiformula.neg, ev_all_c, ev_exs_c, ih]; exact not_forall.symm
  | exs φ ih => simp only [Semiformula.neg, ev_all_c, ev_exs_c, ih]; exact not_exists.symm

private lemma tval_rew {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
    (e : Fin n₂ → ZFSet.{0}) (ε : ξ₂ → ZFSet.{0}) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTv.choose e ε (ω t) = exTv.choose (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) t := by
  cases t with
  | bvar i =>
    exact (tv_bvar (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) i).symm
  | fvar x =>
    exact (tv_fvar (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) x).symm
  | func f v => exact (f : Empty).elim

private lemma tval_bShift {ξ : Type} {n : ℕ} (d : ZFSet.{0}) (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose (Matrix.vecCons d e) ε (Rew.bShift t) = exTv.choose e ε t := by
  cases t with
  | bvar i =>
    exact (tv_bvar (Matrix.vecCons d e) ε (Fin.succ i)).trans
      ((Matrix.cons_val_succ d e i).trans (tv_bvar e ε i).symm)
  | fvar x => exact (tv_fvar (Matrix.vecCons d e) ε x).trans (tv_fvar e ε x).symm
  | func f v => exact (f : Empty).elim

private lemma tval_q {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
    (d : ZFSet.{0}) (e : Fin n₂ → ZFSet.{0}) (ε : ξ₂ → ZFSet.{0}) :
    (fun i => exTv.choose (Matrix.vecCons d e) ε (ω.q (Semiterm.bvar i))) =
      Matrix.vecCons d (fun i => exTv.choose e ε (ω (Semiterm.bvar i))) ∧
    (fun x => exTv.choose (Matrix.vecCons d e) ε (ω.q (Semiterm.fvar x))) =
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) := by
  constructor
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (tv_bvar (Matrix.vecCons d e) ε 0).trans (Matrix.cons_val_zero d e)
    · exact tval_bShift d e ε (ω (Semiterm.bvar j))
  · funext x
    exact tval_bShift d e ε (ω (Semiterm.fvar x))

private lemma ev_rel_congr {ξ₁ ξ₂ : Type} {n₁ n₂ k : ℕ} (r : (ℒₛₑₜ).Rel k)
    (e₁ : Fin n₁ → ZFSet.{0}) (ε₁ : ξ₁ → ZFSet.{0}) (e₂ : Fin n₂ → ZFSet.{0}) (ε₂ : ξ₂ → ZFSet.{0})
    (v₁ : Fin k → Semiterm ℒₛₑₜ ξ₁ n₁) (v₂ : Fin k → Semiterm ℒₛₑₜ ξ₂ n₂)
    (h : ∀ i, exTv.choose e₁ ε₁ (v₁ i) = exTv.choose e₂ ε₂ (v₂ i)) :
    exEv.choose e₁ ε₁ (Semiformula.rel r v₁) ↔ exEv.choose e₂ ε₂ (Semiformula.rel r v₂) := by
  cases r with
  | eq => rw [ev_rel_eq_c, ev_rel_eq_c, h 0, h 1]
  | mem => rw [ev_rel_mem_c, ev_rel_mem_c, h 0, h 1]

private lemma ev_rew {ξ₁ ξ₂ : Type} {n₁ : ℕ} (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    ∀ {n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (e : Fin n₂ → ZFSet.{0}) (ε : ξ₂ → ZFSet.{0}),
    exEv.choose e ε (Semiformula.rewAux ω φ) ↔
      exEv.choose (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
        (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) φ := by
  induction φ with
  | verum =>
    intro n₂ ω e ε
    show exEv.choose e ε Semiformula.verum ↔ _
    rw [ev_verum_c, ev_verum_c]
  | falsum =>
    intro n₂ ω e ε
    show exEv.choose e ε Semiformula.falsum ↔ _
    rw [ev_falsum_c, ev_falsum_c]
  | rel r v =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.rel r (fun i => ω (v i))) ↔ _
    exact ev_rel_congr r _ _ _ _ _ _ (fun i => tval_rew ω e ε (v i))
  | nrel r v =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.nrel r (fun i => ω (v i))) ↔ _
    rw [ev_nrel_c, ev_nrel_c]
    exact not_congr (ev_rel_congr r _ _ _ _ _ _ (fun i => tval_rew ω e ε (v i)))
  | and φ ψ ih1 ih2 =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.and (Semiformula.rewAux ω φ) (Semiformula.rewAux ω ψ)) ↔ _
    rw [ev_and_c, ev_and_c]
    exact and_congr (ih1 ω e ε) (ih2 ω e ε)
  | or φ ψ ih1 ih2 =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.or (Semiformula.rewAux ω φ) (Semiformula.rewAux ω ψ)) ↔ _
    rw [ev_or_c, ev_or_c]
    exact or_congr (ih1 ω e ε) (ih2 ω e ε)
  | all φ ih =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.all (Semiformula.rewAux ω.q φ)) ↔ _
    rw [ev_all_c, ev_all_c]
    refine forall_congr' fun d => ?_
    exact (ih ω.q (Matrix.vecCons d e) ε).trans (ev_congr φ (tval_q ω d e ε).1 (tval_q ω d e ε).2)
  | exs φ ih =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.exs (Semiformula.rewAux ω.q φ)) ↔ _
    rw [ev_exs_c, ev_exs_c]
    refine exists_congr fun d => ?_
    exact (ih ω.q (Matrix.vecCons d e) ε).trans (ev_congr φ (tval_q ω d e ε).1 (tval_q ω d e ε).2)


private lemma ev_subst_gen {ξ : Type} {n m : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ m) (v : Fin m → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⇜ v) ↔ exEv.choose (fun i => exTv.choose e ε (v i)) ε φ := by
  show exEv.choose e ε (Semiformula.rewAux (Rew.subst v) φ) ↔ _
  exact (ev_rew φ (Rew.subst v) e ε).trans (ev_congr φ rfl (funext fun x => tv_fvar e ε x))

private lemma ev_eq {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u := by
  show exEv.choose e ε (Semiformula.rel Language.Set.Rel.eq
    (fun i => (Rew.subst ![t, u]) ((Rew.emb : Rew ℒₛₑₜ Empty 2 ξ 2) (Semiterm.bvar i)))) ↔ _
  rw [ev_rel_eq_c]
  exact Iff.rfl

private lemma ev_mem {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      exTv.choose e ε t ∈ exTv.choose e ε u := by
  show exEv.choose e ε (Semiformula.rel Language.Set.Rel.mem
    (fun i => (Rew.subst ![t, u]) ((Rew.emb : Rew ℒₛₑₜ Empty 2 ξ 2) (Semiterm.bvar i)))) ↔ _
  rw [ev_rel_mem_c]
  exact Iff.rfl

section simpset
variable {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})

@[simp] private lemma tval_bvar (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i : Semiterm ℒₛₑₜ ξ n) = e i := tv_bvar e ε i
@[simp] private lemma tval_fvar (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x : Semiterm ℒₛₑₜ ξ n) = ε x := tv_fvar e ε x
@[simp] private lemma ev_and' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⋏ ψ) ↔ exEv.choose e ε φ ∧ exEv.choose e ε ψ := ev_and_c e ε φ ψ
@[simp] private lemma ev_or' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⋎ ψ) ↔ exEv.choose e ε φ ∨ exEv.choose e ε ψ := ev_or_c e ε φ ψ
@[simp] private lemma ev_not' (φ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (∼φ) ↔ ¬ exEv.choose e ε φ := ev_neg e ε φ
@[simp] private lemma ev_imp' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ 🡒 ψ) ↔ (exEv.choose e ε φ → exEv.choose e ε ψ) := by
  show exEv.choose e ε (Semiformula.or (Semiformula.neg φ) ψ) ↔ _
  rw [ev_or_c, ev_neg]; tauto
@[simp] private lemma ev_iff' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ 🡘 ψ) ↔ (exEv.choose e ε φ ↔ exEv.choose e ε ψ) := by
  show exEv.choose e ε ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
  rw [ev_and', ev_imp', ev_imp']; tauto
@[simp] private lemma ev_all' (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (∀¹ φ) ↔ ∀ d, exEv.choose (Matrix.vecCons d e) ε φ := ev_all_c e ε φ
@[simp] private lemma ev_exs' (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (∃¹ φ) ↔ ∃ d, exEv.choose (Matrix.vecCons d e) ε φ := ev_exs_c e ε φ
@[simp] private lemma ev_top' : exEv.choose e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := ev_verum_c e ε
@[simp] private lemma ev_subst' {m : ℕ} (φ : Semiformula ℒₛₑₜ ξ m) (v : Fin m → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⇜ v) ↔ exEv.choose (fun i => exTv.choose e ε (v i)) ε φ :=
  ev_subst_gen e ε φ v
@[simp] private lemma ev_eq' (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u :=
  ev_eq e ε t u
@[simp] private lemma ev_mem' (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      exTv.choose e ε t ∈ exTv.choose e ε u :=
  ev_mem e ε t u
@[simp] private lemma ev_ballMem (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.ballMem t φ) ↔
      ∀ d ∈ exTv.choose e ε t, exEv.choose (Matrix.vecCons d e) ε φ := by
  show exEv.choose e ε (∀¹ _) ↔ _
  rw [ev_all']
  refine forall_congr' fun d => ?_
  rw [ev_imp', ev_mem']
  simp [tval_bShift]
@[simp] private lemma ev_bexsMem (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.bexsMem t φ) ↔
      ∃ d ∈ exTv.choose e ε t, exEv.choose (Matrix.vecCons d e) ε φ := by
  show exEv.choose e ε (∃¹ _) ↔ _
  rw [ev_exs']
  refine exists_congr fun d => ?_
  show exEv.choose _ ε (Semiformula.and _ _) ↔ _
  rw [ev_and_c, ev_mem']
  simp [tval_bShift]
@[simp] private lemma ev_rel_eq (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := ev_rel_eq_c e ε v
@[simp] private lemma ev_rel_mem (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      exTv.choose e ε (v 0) ∈ exTv.choose e ε (v 1) := ev_rel_mem_c e ε v
end simpset

/- ## Section 1: Uniqueness of Tarski Truth Valuations on Closed Set-Theory Formulas -/

private noncomputable def stdTv {m : ℕ} (e : Fin m → ZFSet.{0})
    (t : Semiterm ℒₛₑₜ Empty m) : ZFSet.{0} :=
  exTv.choose e (Empty.elim : Empty → ZFSet.{0}) t

private def stdEv {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ m) : Prop :=
  exEv.choose e (Empty.elim : Empty → ZFSet.{0}) φ

private lemma stdEv_and {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ ⋏ ψ) ↔ stdEv e φ ∧ stdEv e ψ :=
  ev_and' e Empty.elim φ ψ

private lemma stdEv_or {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ ⋎ ψ) ↔ stdEv e φ ∨ stdEv e ψ :=
  ev_or' e Empty.elim φ ψ

private lemma stdEv_imp {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ 🡒 ψ) ↔ (stdEv e φ → stdEv e ψ) :=
  ev_imp' e Empty.elim φ ψ

private lemma stdEv_iff {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ 🡘 ψ) ↔ (stdEv e φ ↔ stdEv e ψ) :=
  ev_iff' e Empty.elim φ ψ

private lemma stdEv_all {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (∀¹ φ) ↔ ∀ d : ZFSet.{0}, stdEv (d :> e) φ :=
  ev_all' e Empty.elim φ

private lemma stdEv_exs {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (∃¹ φ) ↔ ∃ d : ZFSet.{0}, stdEv (d :> e) φ :=
  ev_exs' e Empty.elim φ

private lemma stdEv_eq {m : ℕ} (e : Fin m → ZFSet.{0}) (t₁ t₂ : Semiterm ℒₛₑₜ Empty m) :
    stdEv e (op(=).operator ![t₁, t₂]) ↔ stdTv e t₁ = stdTv e t₂ :=
  ev_eq' e Empty.elim t₁ t₂

private lemma stdEv_mem {m : ℕ} (e : Fin m → ZFSet.{0}) (t₁ t₂ : Semiterm ℒₛₑₜ Empty m) :
    stdEv e (Semiformula.Operator.Mem.mem.operator ![t₁, t₂]) ↔ stdTv e t₁ ∈ stdTv e t₂ :=
  ev_mem' e Empty.elim t₁ t₂

private lemma stdEv_ballMem {m : ℕ} (e : Fin m → ZFSet.{0}) (t : Semiterm ℒₛₑₜ Empty m)
    (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (Semiformula.ballMem t φ) ↔ ∀ d ∈ stdTv e t, stdEv (d :> e) φ :=
  ev_ballMem e Empty.elim t φ

private lemma stdEv_bexsMem {m : ℕ} (e : Fin m → ZFSet.{0}) (t : Semiterm ℒₛₑₜ Empty m)
    (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (Semiformula.bexsMem t φ) ↔ ∃ d ∈ stdTv e t, stdEv (d :> e) φ :=
  ev_bexsMem e Empty.elim t φ

private lemma stdTv_bvar {m : ℕ} (e : Fin m → ZFSet.{0}) (i : Fin m) :
    stdTv e (#i) = e i :=
  tval_bvar e Empty.elim i

private lemma stdEv_subst1 {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence 1)
    (i₀ : Fin m) :
    stdEv e (φ ⇜ ![#i₀]) ↔ stdEv ![e i₀] φ := by
  unfold stdEv
  rw [ev_subst']
  refine ev_congr φ ?_ rfl
  funext k; fin_cases k; simp

private lemma stdEv_subst2 {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence 2)
    (i₀ i₁ : Fin m) :
    stdEv e (φ ⇜ ![#i₀, #i₁]) ↔ stdEv ![e i₀, e i₁] φ := by
  unfold stdEv
  rw [ev_subst']
  refine ev_congr φ ?_ rfl
  funext k; fin_cases k <;> simp

private lemma stdEv_subst3 {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence 3)
    (i₀ i₁ i₂ : Fin m) :
    stdEv e (φ ⇜ ![#i₀, #i₁, #i₂]) ↔ stdEv ![e i₀, e i₁, e i₂] φ := by
  unfold stdEv
  rw [ev_subst']
  refine ev_congr φ ?_ rfl
  funext k; fin_cases k <;> simp

private lemma closed_term_eq_bvar {m : ℕ} (t : Semiterm ℒₛₑₜ Empty m) :
    ∃ i : Fin m, t = Semiterm.bvar i := by
  cases t with
  | bvar i => exact ⟨i, rfl⟩
  | fvar x => exact x.elim
  | func f _ => exact (f : Empty).elim

private lemma closed_vec2_eq_bvars {m : ℕ} (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) :
    ∃ i j : Fin m, v = ![Semiterm.bvar i, Semiterm.bvar j] := by
  obtain ⟨i, hi⟩ := closed_term_eq_bvar (v 0)
  obtain ⟨j, hj⟩ := closed_term_eq_bvar (v 1)
  refine ⟨i, j, ?_⟩
  funext k
  fin_cases k
  · exact hi
  · exact hj


private lemma tr_rel_iff_stdEv
    (tr : ∀ (m : ℕ), (Fin m → ZFSet.{0}) → Semisentence ℒₛₑₜ m → Prop)
    (heq : ∀ m e (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
      v 0 = Semiterm.bvar i → v 1 = Semiterm.bvar j →
      (tr m e (.rel .eq v) ↔ e i = e j))
    (hmem : ∀ m e (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
      v 0 = Semiterm.bvar i → v 1 = Semiterm.bvar j →
      (tr m e (.rel .mem v) ↔ e i ∈ e j))
    {m k : ℕ} (e : Fin m → ZFSet.{0}) (r : Language.Set.Rel k)
    (v : Fin k → Semiterm ℒₛₑₜ Empty m) :
    tr m e (Semiformula.rel r v) ↔ stdEv e (Semiformula.rel r v) := by
  cases r with
  | eq =>
    obtain ⟨i, hi⟩ := closed_term_eq_bvar (v 0)
    obtain ⟨j, hj⟩ := closed_term_eq_bvar (v 1)
    unfold stdEv
    rw [heq m e v i j hi hj, ev_rel_eq_c, hi, hj]
    simp
  | mem =>
    obtain ⟨i, hi⟩ := closed_term_eq_bvar (v 0)
    obtain ⟨j, hj⟩ := closed_term_eq_bvar (v 1)
    unfold stdEv
    rw [hmem m e v i j hi hj, ev_rel_mem_c, hi, hj]
    simp

private lemma tr_nrel_iff_stdEv
    (tr : ∀ (m : ℕ), (Fin m → ZFSet.{0}) → Semisentence ℒₛₑₜ m → Prop)
    (hneq : ∀ m e (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
      v 0 = Semiterm.bvar i → v 1 = Semiterm.bvar j →
      (tr m e (.nrel .eq v) ↔ e i ≠ e j))
    (hnmem : ∀ m e (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
      v 0 = Semiterm.bvar i → v 1 = Semiterm.bvar j →
      (tr m e (.nrel .mem v) ↔ e i ∉ e j))
    {m k : ℕ} (e : Fin m → ZFSet.{0}) (r : Language.Set.Rel k)
    (v : Fin k → Semiterm ℒₛₑₜ Empty m) :
    tr m e (Semiformula.nrel r v) ↔ stdEv e (Semiformula.nrel r v) := by
  cases r with
  | eq =>
    obtain ⟨i, hi⟩ := closed_term_eq_bvar (v 0)
    obtain ⟨j, hj⟩ := closed_term_eq_bvar (v 1)
    unfold stdEv
    rw [hneq m e v i j hi hj, ev_nrel_c, ev_rel_eq_c, hi, hj]
    simp
  | mem =>
    obtain ⟨i, hi⟩ := closed_term_eq_bvar (v 0)
    obtain ⟨j, hj⟩ := closed_term_eq_bvar (v 1)
    unfold stdEv
    rw [hnmem m e v i j hi hj, ev_nrel_c, ev_rel_mem_c, hi, hj]
    simp

private lemma tr_iff_stdEv
    (tr : ∀ (m : ℕ), (Fin m → ZFSet.{0}) → Semisentence ℒₛₑₜ m → Prop)
    (hverum : ∀ m e, tr m e .verum ↔ True)
    (hfalsum : ∀ m e, tr m e .falsum ↔ False)
    (heq : ∀ m e (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
      v 0 = Semiterm.bvar i → v 1 = Semiterm.bvar j →
      (tr m e (.rel .eq v) ↔ e i = e j))
    (hmem : ∀ m e (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
      v 0 = Semiterm.bvar i → v 1 = Semiterm.bvar j →
      (tr m e (.rel .mem v) ↔ e i ∈ e j))
    (hneq : ∀ m e (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
      v 0 = Semiterm.bvar i → v 1 = Semiterm.bvar j →
      (tr m e (.nrel .eq v) ↔ e i ≠ e j))
    (hnmem : ∀ m e (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
      v 0 = Semiterm.bvar i → v 1 = Semiterm.bvar j →
      (tr m e (.nrel .mem v) ↔ e i ∉ e j))
    (hand : ∀ m e φ ψ, tr m e (.and φ ψ) ↔ tr m e φ ∧ tr m e ψ)
    (hor : ∀ m e φ ψ, tr m e (.or φ ψ) ↔ tr m e φ ∨ tr m e ψ)
    (hall : ∀ m e φ, tr m e (.all φ) ↔ ∀ x : ZFSet.{0}, tr (m + 1) (Matrix.vecCons x e) φ)
    (hexs : ∀ m e φ, tr m e (.exs φ) ↔ ∃ x : ZFSet.{0}, tr (m + 1) (Matrix.vecCons x e) φ) :
    ∀ {m : ℕ} (φ : Semisentence ℒₛₑₜ m) (e : Fin m → ZFSet.{0}),
      tr m e φ ↔ stdEv e φ := by
  intro m φ
  induction φ with
  | verum =>
    intro e
    unfold stdEv
    rw [hverum, ev_verum_c]
  | falsum =>
    intro e
    unfold stdEv
    rw [hfalsum, ev_falsum_c]
  | rel r v =>
    intro e
    exact tr_rel_iff_stdEv tr heq hmem e r v
  | nrel r v =>
    intro e
    exact tr_nrel_iff_stdEv tr hneq hnmem e r v
  | and φ ψ ih1 ih2 =>
    intro e
    unfold stdEv at *
    rw [hand, ev_and_c]
    exact and_congr (ih1 e) (ih2 e)
  | or φ ψ ih1 ih2 =>
    intro e
    unfold stdEv at *
    rw [hor, ev_or_c]
    exact or_congr (ih1 e) (ih2 e)
  | all φ ih =>
    intro e
    unfold stdEv at *
    rw [hall, ev_all_c]
    exact forall_congr' fun d => ih (Matrix.vecCons d e)
  | exs φ ih =>
    intro e
    unfold stdEv at *
    rw [hexs, ev_exs_c]
    exact exists_congr fun d => ih (Matrix.vecCons d e)

/- ## Section 2: `EvalTermAt` Combinators for Formula-as-Function Expressions -/

private def EvalTermAt {m : ℕ} (e : Fin m → ZFSet.{0}) (Ψ : SetTheorySemisentence (m + 1))
    (val : ZFSet.{0}) : Prop :=
  ∀ y : ZFSet.{0}, stdEv (y :> e) Ψ ↔ y = val

private def DefinesConst (Ψ : SetTheorySemisentence 1) (c : ZFSet.{0}) : Prop :=
  ∀ y : ZFSet.{0}, stdEv ![y] Ψ ↔ y = c

private lemma stdEv_e0 (e1 e2 : Fin 0 → ZFSet.{0}) (φ : SetTheorySemisentence 0) :
    stdEv e1 φ ↔ stdEv e2 φ := by
  rw [Subsingleton.elim e1 e2]

private lemma stdEv_e1 (y : ZFSet.{0}) (e : Fin 0 → ZFSet.{0}) (φ : SetTheorySemisentence 1) :
    stdEv (y :> e) φ ↔ stdEv ![y] φ := by
  rw [Subsingleton.elim e ![]]

private lemma et_bvar_succ {m : ℕ} (e : Fin m → ZFSet.{0}) (i : Fin m) :
    EvalTermAt e (op(=).operator (#0 :> #(i.succ) :> ![])) (e i) := by
  intro y
  unfold stdEv
  rw [ev_eq']
  simp [tval_bvar]

private lemma et_bvar1 {m : ℕ} (a : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> e) (op(=).operator (#0 :> #1 :> ![])) a :=
  et_bvar_succ (a :> e) 0

private lemma et_bvar2 {m : ℕ} (a b : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> e) (op(=).operator (#0 :> #2 :> ![])) b :=
  et_bvar_succ (a :> b :> e) 1

private lemma et_bvar3 {m : ℕ} (a b c : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> e) (op(=).operator (#0 :> #3 :> ![])) c :=
  et_bvar_succ (a :> b :> c :> e) 2

private lemma et_bvar4 {m : ℕ} (a b c d : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> d :> e) (op(=).operator (#0 :> #4 :> ![])) d :=
  et_bvar_succ (a :> b :> c :> d :> e) 3

private lemma et_bvar5 {m : ℕ} (a b c d f : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> d :> f :> e) (op(=).operator (#0 :> #5 :> ![])) f :=
  et_bvar_succ (a :> b :> c :> d :> f :> e) 4

private lemma et_bvar6 {m : ℕ} (a b c d f g : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> d :> f :> g :> e) (op(=).operator (#0 :> #6 :> ![])) g :=
  et_bvar_succ (a :> b :> c :> d :> f :> g :> e) 5

private lemma ev_nestFunc0_raw {m : ℕ} (φ : SetTheorySemisentence 1) (y : ZFSet.{0})
    (e : Fin m → ZFSet.{0}) :
    stdEv (y :> e) (Semiformula.nestFormulaeFunc φ ![]) ↔ stdEv ![y] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_imp', ev_top', ev_subst']
  simp only [true_imp_iff]
  refine ev_congr φ ?_ rfl
  funext i
  fin_cases i
  simp [Fin.addNat, tval_bvar]

private lemma et_const0 {m : ℕ} {Ψ : SetTheorySemisentence 1} {c : ZFSet.{0}}
    (hΨ : DefinesConst Ψ c) (e : Fin m → ZFSet.{0}) :
    EvalTermAt e (Semiformula.nestFormulaeFunc Ψ ![]) c := by
  intro y
  rw [ev_nestFunc0_raw]
  exact hΨ y

private lemma ev_nestFunc1_raw {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → ZFSet.{0}} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (y : ZFSet.{0}) :
    stdEv (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀]) ↔ stdEv ![y, v₀] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₀ : ZFSet.{0}, d₀ = v₀ → stdEv ![y, d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [ev_imp', ev_and', ev_top', and_true, ev_subst', ev_subst']
  have he0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin 1).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he1 : (fun k : Fin 2 =>
      exTv.choose (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 1) :> fun i : Fin 1 => #(i.addCast m.succ)) k)) =
      ![y, d₀] := by
    funext k
    fin_cases k <;> simp [Fin.addNat, Fin.addCast, tval_bvar]
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

private lemma et_comp1 {m : ℕ} {φ : SetTheorySemisentence 2} {G : ZFSet.{0} → ZFSet.{0}}
    (hφ : ∀ y x₀, stdEv ![y, x₀] φ ↔ y = G x₀)
    {e : Fin m → ZFSet.{0}} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) :
    EvalTermAt e (Semiformula.nestFormulaeFunc φ ![Ψ₀]) (G v₀) := by
  intro y
  rw [ev_nestFunc1_raw φ h₀ y, hφ y v₀]

private lemma ev_nestFunc2_raw {m : ℕ} (φ : SetTheorySemisentence 3)
    {e : Fin m → ZFSet.{0}}
    {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (h₁ : EvalTermAt e Ψ₁ v₁) (y : ZFSet.{0}) :
    stdEv (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) ↔ stdEv ![y, v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₁ d₀ : ZFSet.{0}, (d₀ = v₀ ∧ d₁ = v₁) → stdEv ![y, d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [ev_all']
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [ev_imp', ev_and', ev_and', ev_top', and_true, ev_subst', ev_subst', ev_subst']
  have he_psi0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he_psi1 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((1 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [h1, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he_phi : (fun k : Fin 3 =>
      exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 2) :> fun i : Fin 2 => #(i.addCast m.succ)) k)) =
      ![y, d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · simp [Fin.addNat, tval_bvar]
    · simp [Fin.addCast, tval_bvar]
    · change exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim (#((1 : Fin 2).addCast m.succ)) = d₁
      simp [h1, tval_bvar]
  rw [he_psi0, he_psi1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

private lemma et_comp2 {m : ℕ} {φ : SetTheorySemisentence 3}
    {G : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}}
    (hφ : ∀ y x₀ x₁, stdEv ![y, x₀, x₁] φ ↔ y = G x₀ x₁)
    {e : Fin m → ZFSet.{0}} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (h₁ : EvalTermAt e Ψ₁ v₁) :
    EvalTermAt e (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) (G v₀ v₁) := by
  intro y
  rw [ev_nestFunc2_raw φ h₀ h₁ y, hφ y v₀ v₁]

private lemma ev_nest1 {m : ℕ} (φ : SetTheorySemisentence 1)
    {e : Fin m → ZFSet.{0}} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) :
    stdEv e (Semiformula.nestFormulae φ ![Ψ₀]) ↔ stdEv ![v₀] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₀ : ZFSet.{0}, d₀ = v₀ → stdEv ![d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [ev_imp', ev_and', ev_top', and_true, ev_subst', ev_subst']
  have he0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> e) Empty.elim
        ((#((0 : Fin 1).addCast m) :> fun j : Fin m => #(j.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he1 : (fun k : Fin 1 =>
      exTv.choose (d₀ :> e) Empty.elim (#(k.addCast m))) = ![d₀] := by
    funext k
    fin_cases k
    simp [Fin.addCast, tval_bvar]
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

private lemma ev_nest2 {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → ZFSet.{0}} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (h₁ : EvalTermAt e Ψ₁ v₁) :
    stdEv e (Semiformula.nestFormulae φ ![Ψ₀, Ψ₁]) ↔ stdEv ![v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₁ d₀ : ZFSet.{0}, (d₀ = v₀ ∧ d₁ = v₁) → stdEv ![d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [ev_all']
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [ev_imp', ev_and', ev_and', ev_top', and_true, ev_subst', ev_subst', ev_subst']
  have he0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> e) Empty.elim
        ((#((0 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he1 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> e) Empty.elim
        ((#((1 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [h1, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he_phi : (fun k : Fin 2 =>
      exTv.choose (d₀ :> d₁ :> e) Empty.elim (#(k.addCast m))) = ![d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · simp [Fin.addCast, tval_bvar]
    · change exTv.choose (d₀ :> d₁ :> e) Empty.elim (#((1 : Fin 2).addCast m)) = d₁
      simp [h1, tval_bvar]
  rw [he0, he1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

private lemma ev_faf_eq {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ = v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_eq'] at hv2
    simpa [tval_bvar] using hv2
  · intro heq d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_eq']
    simpa [tval_bvar] using heq

private lemma ev_faf_ne {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ ≠ v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_not', ev_eq'] at hv2
    simpa [tval_bvar] using hv2
  · intro hne d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_not', ev_eq']
    simpa [tval_bvar] using hne

private lemma ev_faf_mem {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      v₁ ∈ v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_mem'] at hv2
    simpa [tval_bvar] using hv2
  · intro hmem d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_mem']
    simpa [tval_bvar] using hmem

private lemma ev_faf_notMem {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      v₁ ∉ v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_not', ev_mem'] at hv2
    simpa [tval_bvar] using hv2
  · intro hnm d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_not', ev_mem']
    simpa [tval_bvar] using hnm

private lemma ev_faf_ball {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : ZFSet.{0}}
    (h₁ : EvalTermAt e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    stdEv e (∀¹ (T₁ 🡒 Semiformula.ballMem (#0) φ)) ↔
      ∀ x ∈ v₁, stdEv (x :> v₁ :> e) φ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h x hx
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_ballMem, tval_bvar] at hv1
    exact hv1 x hx
  · intro h d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_ballMem, tval_bvar]
    exact h

private lemma ev_faf_bexs {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : ZFSet.{0}}
    (h₁ : EvalTermAt e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    stdEv e (∀¹ (T₁ 🡒 Semiformula.bexsMem (#0) φ)) ↔
      ∃ x ∈ v₁, stdEv (x :> v₁ :> e) φ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_bexsMem, tval_bvar] at hv1
    exact hv1
  · intro h d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_bexsMem, tval_bvar]
    exact h

private lemma ev_existsUnique {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence (m + 1)) :
    stdEv e (∃¹! φ) ↔ ∃! y, stdEv (y :> e) φ := by
  unfold Semiformula.existsUnique stdEv ExistsUnique
  rw [ev_exs']
  refine exists_congr fun y => ?_
  rw [ev_and', ev_subst', ev_all']
  have he1 : (fun k : Fin (m + 1) =>
      exTv.choose (y :> e) Empty.elim
        ((#0 :> fun x : Fin m => #(BinderNotation.finSuccItr x 1)) k)) = (y :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [tval_bvar]
    · simp [BinderNotation.finSuccItr, tval_bvar]
  rw [he1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp', ev_subst', ev_eq']
  have he2 : (fun k : Fin (m + 1) =>
      exTv.choose (z :> y :> e) Empty.elim
        ((#0 :> fun x : Fin m => #(BinderNotation.finSuccItr x 2)) k)) = (z :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [tval_bvar]
    · simp [BinderNotation.finSuccItr, tval_bvar]
  rw [he2]
  simp [tval_bvar]

/- ## Section 3: Von Neumann Ordinals, Pairs, Projections, Functions, and Encoded Integers -/

private def vnNat : ℕ → ZFSet.{0}
  | 0 => ∅
  | k + 1 => insert (vnNat k) (vnNat k)

private noncomputable def vnOmega : ZFSet.{0} := ZFSet.range vnNat

private lemma mem_vnNat_iff {x : ZFSet.{0}} {m : ℕ} :
    x ∈ vnNat m ↔ ∃ k < m, x = vnNat k := by
  induction m with
  | zero =>
    simp [vnNat]
  | succ m ih =>
    simp only [vnNat, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hlt, rfl⟩

private lemma vnNat_lt_mem {a b : ℕ} (h : a < b) : vnNat a ∈ vnNat b :=
  mem_vnNat_iff.mpr ⟨a, h, rfl⟩

private lemma vnNat_injective : Function.Injective vnNat := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hm : vnNat a ∈ vnNat b := vnNat_lt_mem hlt
    rw [← hab] at hm
    exact False.elim (ZFSet.mem_irrefl _ hm)
  · rfl
  · have hm : vnNat b ∈ vnNat a := vnNat_lt_mem hgt
    rw [hab] at hm
    exact False.elim (ZFSet.mem_irrefl _ hm)

private lemma mem_vnOmega_iff_inductive (x : ZFSet.{0}) :
    x ∈ vnOmega ↔ ∀ I : ZFSet.{0}, (∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I) → x ∈ I := by
  unfold vnOmega
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨k, rfl⟩ I ⟨h0, hsucc⟩
    induction k with
    | zero => exact h0
    | succ k ih => exact hsucc (vnNat k) ih
  · intro h
    apply ZFSet.mem_range.mp
    refine h (ZFSet.range vnNat) ⟨⟨0, rfl⟩ |> ZFSet.mem_range.mpr, ?_⟩
    intro y hy
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hy
    exact ZFSet.mem_range.mpr ⟨k + 1, rfl⟩

/- Basic `SetTheory` definitions -/

private lemma ev_isEmpty (x : ZFSet.{0}) : stdEv ![x] SetTheory.isEmpty ↔ x = ∅ := by
  unfold SetTheory.isEmpty stdEv
  simp [ZFSet.eq_empty]

private lemma ev_isNonempty (x : ZFSet.{0}) : stdEv ![x] SetTheory.isNonempty ↔ x.Nonempty := by
  unfold SetTheory.isNonempty stdEv
  rw [ev_exs']
  refine exists_congr fun y => ?_
  rw [ev_mem']
  simp

private lemma ev_isSubsetOf (x y : ZFSet.{0}) : stdEv ![x, y] SetTheory.isSubsetOf ↔ x ⊆ y := by
  unfold SetTheory.isSubsetOf stdEv
  simp [ZFSet.subset_def]

private lemma ev_doubleton (p x y : ZFSet.{0}) :
    stdEv ![p, x, y] SetTheory.doubleton.dfn ↔ p = ({x, y} : ZFSet.{0}) := by
  unfold SetTheory.doubleton.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ p ↔ z = x ∨ z = y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_or, stdEv_eq, stdEv_eq]
    simp only [stdTv_bvar]
    rfl
  · constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    · rintro rfl z
      rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]

private lemma ev_singleton (p x : ZFSet.{0}) :
    stdEv ![p, x] SetTheory.singleton.dfn ↔ p = ({x} : ZFSet.{0}) := by
  unfold SetTheory.singleton.dfn
  exact (stdEv_subst3 _ _ _ _ _).trans
    ((ev_doubleton p x x).trans (by rw [ZFSet.pair_eq_singleton]))

private lemma ev_sUnion (u x : ZFSet.{0}) :
    stdEv ![u, x] SetTheory.sUnion.dfn ↔ u = ZFSet.sUnion x := by
  unfold SetTheory.sUnion.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ u ↔ ∃ y ∈ x, z ∈ y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_bexsMem]
    simp only [stdTv_bvar]
    exact iff_congr Iff.rfl (exists_congr fun y => and_congr_right fun _ => by
      rw [stdEv_mem]; simp only [stdTv_bvar]; rfl)
  · constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_sUnion]
    · rintro rfl z
      rw [ZFSet.mem_sUnion]

private lemma ev_union (u x y : ZFSet.{0}) :
    stdEv ![u, x, y] SetTheory.union.dfn ↔ u = x ∪ y := by
  unfold SetTheory.union.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ d : ZFSet.{0}, d = ({x, y} : ZFSet.{0}) → u = ZFSet.sUnion d).trans ?_
  · refine forall_congr' fun d => ?_
    rw [stdEv_imp]
    exact imp_congr
      ((stdEv_subst3 _ _ _ _ _).trans (ev_doubleton d x y))
      ((stdEv_subst2 _ _ _ _).trans (ev_sUnion u d))
  · rw [← ZFSet.sUnion_pair]
    exact ⟨fun h => h ({x, y} : ZFSet.{0}) rfl, fun h d hd => hd ▸ h⟩

private lemma ev_insert (u x y : ZFSet.{0}) :
    stdEv ![u, x, y] SetTheory.insert.dfn ↔ u = insert x y := by
  unfold SetTheory.insert.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ s : ZFSet.{0}, s = ({x} : ZFSet.{0}) → u = s ∪ y).trans ?_
  · refine forall_congr' fun s => ?_
    rw [stdEv_imp]
    exact imp_congr
      ((stdEv_subst2 _ _ _ _).trans (ev_singleton s x))
      ((stdEv_subst3 _ _ _ _ _).trans (ev_union u s y))
  · rw [ZFSet.insert_eq]
    exact ⟨fun h => h ({x} : ZFSet.{0}) rfl, fun h s hs => hs ▸ h⟩

private lemma ev_sInter (u x : ZFSet.{0}) :
    stdEv ![u, x] SetTheory.sInter.dfn ↔ u = ZFSet.sInter x := by
  unfold SetTheory.sInter.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ u ↔ x.Nonempty ∧ ∀ y ∈ x, z ∈ y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_and, stdEv_ballMem]
    simp only [stdTv_bvar]
    refine iff_congr Iff.rfl (and_congr ((stdEv_subst1 _ _ _).trans (ev_isNonempty x)) ?_)
    exact forall₂_congr fun y _ => by rw [stdEv_mem]; simp only [stdTv_bvar]; rfl
  · rcases ZFSet.eq_empty_or_nonempty x with rfl | hne
    · simp only [ZFSet.not_nonempty_empty, false_and, iff_false, ZFSet.sInter_empty, ZFSet.eq_empty]
    · constructor
      · intro h
        ext z
        rw [h z, ZFSet.mem_sInter hne]
        exact ⟨And.right, fun hall => ⟨hne, hall⟩⟩
      · rintro rfl z
        rw [ZFSet.mem_sInter hne]
        exact ⟨fun hall => ⟨hne, hall⟩, And.right⟩

private lemma ev_kpair (k x y : ZFSet.{0}) :
    stdEv ![k, x, y] SetTheory.kpair.dfn ↔ k = ZFSet.pair x y := by
  unfold SetTheory.kpair.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ x' : ZFSet.{0}, x' = ({x} : ZFSet.{0}) →
      ∀ z : ZFSet.{0}, z = ({x, y} : ZFSet.{0}) → k = ({x', z} : ZFSet.{0})).trans ?_
  · refine forall_congr' fun x' => ?_
    rw [stdEv_imp, stdEv_all]
    refine imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_singleton x' x)) (forall_congr' fun z => ?_)
    rw [stdEv_imp]
    exact imp_congr
      ((stdEv_subst3 _ _ _ _ _).trans (ev_doubleton z x y))
      ((stdEv_subst3 _ _ _ _ _).trans (ev_doubleton k x' z))
  · unfold ZFSet.pair
    exact ⟨fun h => h ({x} : ZFSet.{0}) rfl ({x, y} : ZFSet.{0}) rfl,
      fun h x' hx' z hz => by subst hx' hz; exact h⟩

private def pi1Val (w : ZFSet.{0}) : ZFSet.{0} := ZFSet.sUnion (ZFSet.sInter w)

private def pi2Val (w : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sUnion ((ZFSet.sUnion w).sep (fun z => z ∈ ZFSet.sInter w → ZFSet.sUnion w = ZFSet.sInter w))

private lemma sInter_kpair (a b : ZFSet.{0}) :
    ZFSet.sInter (ZFSet.pair a b) = ({a} : ZFSet.{0}) := by
  have hne : (ZFSet.pair a b).Nonempty := ⟨({a} : ZFSet.{0}), by simp [ZFSet.pair]⟩
  ext z
  rw [ZFSet.mem_sInter hne, ZFSet.mem_singleton]
  constructor
  · intro h
    exact ZFSet.mem_singleton.mp (h ({a} : ZFSet.{0}) (by simp [ZFSet.pair]))
  · intro hza y hy
    subst hza
    have hy' : y = ({z} : ZFSet.{0}) ∨ y = ({z, b} : ZFSet.{0}) := by
      simpa [ZFSet.pair] using hy
    rcases hy' with rfl | rfl <;> simp

private lemma sUnion_kpair (a b : ZFSet.{0}) :
    ZFSet.sUnion (ZFSet.pair a b) = ({a, b} : ZFSet.{0}) := by
  ext z
  simp only [ZFSet.pair, ZFSet.mem_sUnion, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨w, (rfl | rfl), hz⟩
    · exact Or.inl (ZFSet.mem_singleton.mp hz)
    · simpa [ZFSet.mem_insert_iff, ZFSet.mem_singleton] using hz
  · rintro (hza | hzb)
    · subst hza
      exact ⟨({z} : ZFSet.{0}), Or.inl rfl, ZFSet.mem_singleton.mpr rfl⟩
    · subst hzb
      exact ⟨({a, z} : ZFSet.{0}), Or.inr rfl, by simp⟩

private lemma pi1Val_pair (a b : ZFSet.{0}) : pi1Val (ZFSet.pair a b) = a := by
  unfold pi1Val
  rw [sInter_kpair, ZFSet.sUnion_singleton]

private lemma pi2Val_pair (a b : ZFSet.{0}) : pi2Val (ZFSet.pair a b) = b := by
  unfold pi2Val
  rw [sUnion_kpair, sInter_kpair]
  by_cases hab : a = b
  · subst hab
    have hsep : ({a, a} : ZFSet.{0}).sep
        (fun z => z ∈ ({a} : ZFSet.{0}) → ({a, a} : ZFSet.{0}) = ({a} : ZFSet.{0})) =
        ({a} : ZFSet.{0}) := by
      ext z
      simp [ZFSet.pair_eq_singleton]
    rw [hsep, ZFSet.sUnion_singleton]
  · have hne_ui : ({a, b} : ZFSet.{0}) ≠ ({a} : ZFSet.{0}) := by
      intro heq
      have hb : b ∈ ({a} : ZFSet.{0}) := heq ▸ (by simp : b ∈ ({a, b} : ZFSet.{0}))
      exact hab (ZFSet.mem_singleton.mp hb).symm
    have hsep : ({a, b} : ZFSet.{0}).sep
        (fun z => z ∈ ({a} : ZFSet.{0}) → ({a, b} : ZFSet.{0}) = ({a} : ZFSet.{0})) =
        ({b} : ZFSet.{0}) := by
      ext z
      simp only [ZFSet.mem_sep, ZFSet.mem_insert_iff, ZFSet.mem_singleton, hne_ui, imp_false]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2,
        fun hz => ⟨Or.inr hz, fun hza => hab (hza.symm.trans hz)⟩⟩
    rw [hsep, ZFSet.sUnion_singleton]

private lemma ev_pi1 (p w : ZFSet.{0}) :
    stdEv ![p, w] SetTheory.kpair.π₁.dfn ↔ p = pi1Val w := by
  unfold SetTheory.kpair.π₁.dfn pi1Val
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ i : ZFSet.{0}, i = ZFSet.sInter w → p = ZFSet.sUnion i).trans
    ⟨fun h => h (ZFSet.sInter w) rfl, fun h i hi => hi ▸ h⟩
  refine forall_congr' fun i => ?_
  rw [stdEv_imp]
  exact imp_congr
    ((stdEv_subst2 _ _ _ _).trans (ev_sInter i w))
    ((stdEv_subst2 _ _ _ _).trans (ev_sUnion p i))

private lemma ev_pi2 (p w : ZFSet.{0}) :
    stdEv ![p, w] SetTheory.kpair.π₂.dfn ↔ p = pi2Val w := by
  unfold SetTheory.kpair.π₂.dfn pi2Val
  rw [stdEv_all]
  let u0 := ZFSet.sUnion w
  let i0 := ZFSet.sInter w
  let s0 := u0.sep (fun z => z ∈ i0 → u0 = i0)
  refine (?_ : _ ↔ ∀ u : ZFSet.{0}, u = u0 → ∀ i : ZFSet.{0}, i = i0 →
      ∀ s : ZFSet.{0}, (∀ z : ZFSet.{0}, z ∈ s ↔ z ∈ u ∧ (z ∈ i → u = i)) →
        p = ZFSet.sUnion s).trans ?_
  · refine forall_congr' fun u => ?_
    rw [stdEv_imp, stdEv_all]
    refine imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_sUnion u w)) (forall_congr' fun i => ?_)
    rw [stdEv_imp, stdEv_all]
    refine imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_sInter i w)) (forall_congr' fun s => ?_)
    rw [stdEv_imp, stdEv_all]
    refine imp_congr (forall_congr' fun z => ?_) ((stdEv_subst2 _ _ _ _).trans (ev_sUnion p s))
    rw [stdEv_iff, stdEv_mem, stdEv_and, stdEv_mem, stdEv_imp, stdEv_mem, stdEv_eq]
    simp only [stdTv_bvar]
    rfl
  · constructor
    · intro h
      exact h u0 rfl i0 rfl s0 (fun z => ZFSet.mem_sep)
    · intro hp u hu i hi s hs
      subst hu hi
      have hseq : s = s0 := by
        ext z
        rw [hs z, ZFSet.mem_sep]
      rw [hseq, hp]

private lemma ev_prod (p X Y : ZFSet.{0}) :
    stdEv ![p, X, Y] SetTheory.prod.dfn ↔ p = ZFSet.prod X Y := by
  unfold SetTheory.prod.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ p ↔ ∃ x ∈ X, ∃ y ∈ Y, z = ZFSet.pair x y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_bexsMem]
    simp only [stdTv_bvar]
    refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun _ => ?_)
    rw [stdEv_bexsMem]
    simp only [stdTv_bvar]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    exact (stdEv_subst3 _ _ _ _ _).trans (ev_kpair z x y)
  · simp_rw [← ZFSet.mem_prod]
    exact ⟨fun h => ZFSet.ext h, fun h z => by rw [h]⟩

private lemma ev_succ (y x : ZFSet.{0}) :
    stdEv ![y, x] SetTheory.succ.dfn ↔ y = insert x x := by
  unfold SetTheory.succ.dfn SetTheory.isSucc
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ y ↔ z = x ∨ z ∈ x).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_or, stdEv_eq, stdEv_mem]
    simp only [stdTv_bvar]
    rfl
  · constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_insert_iff]
    · rintro rfl z
      rw [ZFSet.mem_insert_iff]

private lemma ev_IsInductive (I : ZFSet.{0}) :
    stdEv ![I] SetTheory.IsInductive.dfn ↔ (∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I) := by
  unfold SetTheory.IsInductive.dfn
  rw [stdEv_and, stdEv_all, stdEv_ballMem]
  simp only [stdTv_bvar]
  refine and_congr ?_ ?_
  · refine (?_ : _ ↔ ∀ e : ZFSet.{0}, e = ∅ → e ∈ I).trans
      ⟨fun h => h ∅ rfl, fun h e he => he.symm ▸ h⟩
    refine forall_congr' fun e => ?_
    rw [stdEv_imp, stdEv_mem]
    simp only [stdTv_bvar]
    exact imp_congr ((stdEv_subst1 _ _ _).trans (ev_isEmpty e)) Iff.rfl
  · refine forall₂_congr fun y _ => ?_
    rw [stdEv_all]
    refine (?_ : _ ↔ ∀ y' : ZFSet.{0}, y' = insert y y → y' ∈ I).trans
      ⟨fun h => h (insert y y) rfl, fun h y' hy' => hy'.symm ▸ h⟩
    refine forall_congr' fun y' => ?_
    rw [stdEv_imp, stdEv_mem]
    simp only [stdTv_bvar]
    exact imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_succ y' y)) Iff.rfl

private lemma dc_isω : DefinesConst SetTheory.isω vnOmega := by
  intro w
  unfold SetTheory.isω
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ x : ZFSet.{0},
      x ∈ w ↔ ∀ I : ZFSet.{0}, (∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I) → x ∈ I).trans ?_
  · refine forall_congr' fun x => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_all]
    simp only [stdTv_bvar]
    refine iff_congr Iff.rfl (forall_congr' fun I => ?_)
    rw [stdEv_imp, stdEv_mem]
    simp only [stdTv_bvar]
    exact imp_congr ((stdEv_subst1 _ _ _).trans (ev_IsInductive I)) Iff.rfl
  · simp_rw [← mem_vnOmega_iff_inductive]
    exact ⟨fun h => ZFSet.ext h, fun h x => by rw [h]⟩

/- `range.dfn`, `function.dfn`, `IsFunction.dfn`, `value.dfn` -/

private def relRange (R : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.sUnion (ZFSet.sUnion R)).sep (fun y => ∃ x, ZFSet.pair x y ∈ R)

private lemma mem_relRange {R y : ZFSet.{0}} :
    y ∈ relRange R ↔ ∃ x, ZFSet.pair x y ∈ R := by
  unfold relRange
  rw [ZFSet.mem_sep]
  refine ⟨And.right, fun ⟨x, hx⟩ => ⟨?_, x, hx⟩⟩
  rw [ZFSet.mem_sUnion]
  refine ⟨({x, y} : ZFSet.{0}), ?_, by simp⟩
  rw [ZFSet.mem_sUnion]
  exact ⟨ZFSet.pair x y, hx, by simp [ZFSet.pair]⟩

private lemma ev_range (r R : ZFSet.{0}) :
    stdEv ![r, R] SetTheory.range.dfn ↔ r = relRange R := by
  unfold SetTheory.range.dfn
  change stdEv ![r, R] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ y : ZFSet.{0}, y ∈ r ↔ ∃ x, ZFSet.pair x y ∈ R).trans ?_
  · refine forall_congr' fun y => ?_
    rw [stdEv_iff]
    refine iff_congr ?_ ?_
    · exact ev_faf_mem (et_bvar1 y _) (et_bvar3 _ y r _)
    · rw [stdEv_exs]
      refine exists_congr fun x => ?_
      exact ev_faf_mem
        (et_comp2 ev_kpair (et_bvar1 x _) (et_bvar2 x y _))
        (et_bvar5 _ x y r R _)
  · simp_rw [← mem_relRange]
    exact ⟨fun h => ZFSet.ext h, fun h y => by rw [h]⟩

private lemma ev_function (F Y X : ZFSet.{0}) :
    stdEv ![F, Y, X] SetTheory.function.dfn ↔ F = ZFSet.funs X Y := by
  unfold SetTheory.function.dfn
  change stdEv ![F, Y, X] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ f : ZFSet.{0}, f ∈ F ↔ f ∈ ZFSet.funs X Y).trans
    ⟨fun h => ZFSet.ext h, fun h f => by rw [h]⟩
  refine forall_congr' fun f => ?_
  rw [stdEv_iff]
  refine iff_congr (ev_faf_mem (et_bvar1 f _) (et_bvar3 _ f F _)) ?_
  rw [stdEv_and, ZFSet.mem_funs, ZFSet.IsFunc]
  refine and_congr ?_ ?_
  · rw [ev_nest2 SetTheory.isSubsetOf (et_bvar1 f _)
      (et_comp2 ev_prod (et_bvar4 f F Y X _) (et_bvar3 f F Y _)), ev_isSubsetOf]
  · rw [ev_faf_ball (et_bvar4 f F Y X _)]
    refine forall₂_congr fun x _ => ?_
    rw [ev_existsUnique]
    refine existsUnique_congr fun y => ?_
    exact ev_faf_mem
      (et_comp2 ev_kpair (et_bvar2 y x _) (et_bvar1 y _))
      (et_bvar5 _ y x _ f _)

private lemma ev_IsFunction (f : ZFSet.{0}) :
    stdEv ![f] SetTheory.IsFunction.dfn ↔ ∃ X Y : ZFSet.{0}, f ∈ ZFSet.funs X Y := by
  unfold SetTheory.IsFunction.dfn
  change stdEv ![f] (∃¹ ∃¹ _) ↔ _
  rw [stdEv_exs]
  refine exists_congr fun X => ?_
  rw [stdEv_exs]
  refine exists_congr fun Y => ?_
  exact ev_faf_mem (et_bvar3 Y X f _)
    (et_comp2 ev_function (et_bvar2 _ Y _) (et_bvar3 _ Y X _))

private def zfcApp (f x : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.sUnion (relRange f)).sep (fun z => ∃ y, z ∈ y ∧ ZFSet.pair x y ∈ f)

private lemma ev_value (v f x : ZFSet.{0}) :
    stdEv ![v, f, x] SetTheory.value.dfn ↔ v = zfcApp f x := by
  unfold SetTheory.value.dfn
  change stdEv ![v, f, x] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0},
      z ∈ v ↔ z ∈ ZFSet.sUnion (relRange f) ∧ ∃ y, z ∈ y ∧ ZFSet.pair x y ∈ f).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff]
    refine iff_congr (ev_faf_mem (et_bvar1 z _) (et_bvar3 _ z v _)) ?_
    rw [stdEv_and]
    refine and_congr ?_ ?_
    · exact ev_faf_mem (et_bvar1 z _)
        (et_comp1 ev_sUnion (et_comp1 ev_range (et_bvar4 _ z v f _)))
    · rw [stdEv_exs]
      refine exists_congr fun y => ?_
      rw [stdEv_and]
      refine and_congr
        (ev_faf_mem (et_bvar2 y z _) (et_bvar2 _ y _))
        (ev_faf_mem (et_comp2 ev_kpair (et_bvar5 y z v f x _) (et_bvar1 y _))
          (et_bvar5 _ y z v f _))
  · unfold zfcApp
    constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_sep]
    · rintro rfl z
      rw [ZFSet.mem_sep]

private lemma zfcApp_of_mem_funs {X Y f x y : ZFSet.{0}}
    (hf : f ∈ ZFSet.funs X Y) (_hx : x ∈ X) (hpair : ZFSet.pair x y ∈ f) :
    zfcApp f x = y := by
  rw [ZFSet.mem_funs] at hf
  obtain ⟨_, huniq⟩ := hf
  obtain ⟨y0, hy0_mem, hy0_eq⟩ := huniq x _hx
  have hy_eq : y = y0 := hy0_eq y hpair
  subst hy_eq
  ext z
  unfold zfcApp
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, y', hz', hp'⟩
    have rfl' : y' = y := hy0_eq y' hp'
    rwa [← rfl']
  · intro hz
    refine ⟨?_, y, hz, hy0_mem⟩
    rw [ZFSet.mem_sUnion]
    exact ⟨y, mem_relRange.mpr ⟨x, hy0_mem⟩, hz⟩

private lemma zfcApp_mem_codomain {X Y f x : ZFSet.{0}}
    (hf : f ∈ ZFSet.funs X Y) (hx : x ∈ X) :
    zfcApp f x ∈ Y := by
  have hf' := ZFSet.mem_funs.mp hf
  obtain ⟨y, hy, _⟩ := hf'.2 x hx
  rw [zfcApp_of_mem_funs hf hx hy]
  exact (ZFSet.pair_mem_prod.mp (hf'.1 hy)).2

private lemma funs_ext {X Y f1 f2 : ZFSet.{0}}
    (hf1 : f1 ∈ ZFSet.funs X Y) (hf2 : f2 ∈ ZFSet.funs X Y)
    (heq : ∀ x ∈ X, zfcApp f1 x = zfcApp f2 x) : f1 = f2 := by
  obtain ⟨hsub1, huniq1⟩ := ZFSet.mem_funs.mp hf1
  obtain ⟨hsub2, huniq2⟩ := ZFSet.mem_funs.mp hf2
  ext p
  constructor
  · intro hp1
    obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.mp (hsub1 hp1)
    have ha1 := zfcApp_of_mem_funs hf1 hx hp1
    obtain ⟨y2, hy2, _⟩ := huniq2 x hx
    have ha2 := zfcApp_of_mem_funs hf2 hx hy2
    have hy_eq : y = y2 := by rw [← ha1, heq x hx, ha2]
    rwa [hy_eq]
  · intro hp2
    obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.mp (hsub2 hp2)
    have ha2 := zfcApp_of_mem_funs hf2 hx hp2
    obtain ⟨y1, hy1, _⟩ := huniq1 x hx
    have ha1 := zfcApp_of_mem_funs hf1 hx hy1
    have hy_eq : y = y1 := by rw [← ha2, ← heq x hx, ha1]
    rwa [hy_eq]

/- `Constant14` numerals, finite sets, and encoded integers -/

private lemma dc_zero : DefinesConst Constant14.zero ∅ := by
  intro z
  unfold Constant14.zero
  exact (stdEv_subst1 _ _ _).trans (ev_isEmpty z)

private lemma dc_numeral (k : ℕ) : DefinesConst (Constant14.numeral k) (vnNat k) := by
  induction k with
  | zero => exact dc_zero
  | succ k ih =>
    intro y
    unfold Constant14.numeral vnNat
    exact et_comp1 ev_succ ih y

private lemma dc_setPair {Ψ₁ Ψ₂ : SetTheorySemisentence 1} {v₁ v₂ : ZFSet.{0}}
    (h₁ : DefinesConst Ψ₁ v₁) (h₂ : DefinesConst Ψ₂ v₂) :
    DefinesConst (Constant14.setPair Ψ₁ Ψ₂) (ZFSet.pair v₁ v₂) := by
  intro y
  unfold Constant14.setPair
  have h := et_comp2 ev_kpair (h₁ ·) (h₂ ·) y
  rwa [stdEv_e1] at h

private lemma dc_setTriple {Ψ₁ Ψ₂ Ψ₃ : SetTheorySemisentence 1} {v₁ v₂ v₃ : ZFSet.{0}}
    (h₁ : DefinesConst Ψ₁ v₁) (h₂ : DefinesConst Ψ₂ v₂) (h₃ : DefinesConst Ψ₃ v₃) :
    DefinesConst (Constant14.setTriple Ψ₁ Ψ₂ Ψ₃) (ZFSet.pair v₁ (ZFSet.pair v₂ v₃)) :=
  dc_setPair h₁ (dc_setPair h₂ h₃)

private def listToZFSet : List ZFSet.{0} → ZFSet.{0}
  | [] => ∅
  | x :: xs => insert x (listToZFSet xs)

private lemma mem_listToZFSet {z : ZFSet.{0}} {xs : List ZFSet.{0}} :
    z ∈ listToZFSet xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [listToZFSet]
  | cons x xs ih => simp [listToZFSet, ih]

private lemma dc_finiteSet_map {α : Type*} (l : List α)
    (fForm : α → SetTheorySemisentence 1) (fVal : α → ZFSet.{0})
    (hf : ∀ a, DefinesConst (fForm a) (fVal a)) :
    DefinesConst (Constant14.finiteSet (l.map fForm)) (listToZFSet (l.map fVal)) := by
  induction l with
  | nil => exact dc_zero
  | cons a as ih =>
    intro y
    simp only [List.map_cons, Constant14.finiteSet, listToZFSet]
    have h := et_comp2 ev_insert (hf a ·) (ih ·) y
    rwa [stdEv_e1] at h

private noncomputable def intSet : ZFSet.{0} := ZFSet.prod (vnNat 2) vnOmega

private lemma dc_integers : DefinesConst Constant14.integers intSet := by
  intro y
  unfold Constant14.integers intSet
  exact ev_faf_eq (et_bvar1 y _)
    (et_comp2 ev_prod (et_const0 (dc_numeral 2) _) (et_const0 dc_isω _))

private def encodeInt : ℤ → ZFSet.{0}
  | Int.ofNat k => ZFSet.pair (vnNat 0) (vnNat k)
  | Int.negSucc k => ZFSet.pair (vnNat 1) (vnNat k)

private lemma encodeInt_mem (z : ℤ) : encodeInt z ∈ intSet := by
  unfold intSet
  cases z with
  | ofNat k =>
    exact ZFSet.pair_mem_prod.mpr
      ⟨vnNat_lt_mem (by decide : 0 < 2), ZFSet.mem_range.mpr ⟨k, rfl⟩⟩
  | negSucc k =>
    exact ZFSet.pair_mem_prod.mpr
      ⟨vnNat_lt_mem (by decide : 1 < 2), ZFSet.mem_range.mpr ⟨k, rfl⟩⟩

private lemma mem_intSet_iff {w : ZFSet.{0}} :
    w ∈ intSet ↔ ∃ z : ℤ, w = encodeInt z := by
  refine ⟨?_, fun ⟨z, hz⟩ => hz ▸ encodeInt_mem z⟩
  unfold intSet vnOmega
  intro hw
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
  obtain ⟨s, hs, rfl⟩ := mem_vnNat_iff.mp ha
  obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hb
  interval_cases s
  · exact ⟨Int.ofNat k, rfl⟩
  · exact ⟨Int.negSucc k, rfl⟩

private lemma encodeInt_injective : Function.Injective encodeInt := by
  intro z1 z2 heq
  cases z1 <;> cases z2 <;> simp only [encodeInt, ZFSet.pair_inj] at heq
  · rw [vnNat_injective heq.2]
  · exfalso; exact absurd (vnNat_injective heq.1) (by decide)
  · exfalso; exact absurd (vnNat_injective heq.1) (by decide)
  · rw [vnNat_injective heq.2]

private lemma dc_integerZero : DefinesConst Constant14.integerZero (encodeInt 0) := by
  intro y
  unfold Constant14.integerZero
  exact ev_faf_eq (et_bvar1 y _)
    (et_comp2 ev_kpair (et_const0 (dc_numeral 0) _) (et_const0 (dc_numeral 0) _))

private lemma ev_integerSucc_encode (z : ℤ) (w' : ZFSet.{0}) :
    stdEv ![w', encodeInt z] Constant14.integerSucc.dfn ↔ w' = encodeInt (z + 1) := by
  unfold Constant14.integerSucc.dfn
  rw [stdEv_or, stdEv_and, stdEv_and]
  rw [ev_faf_mem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _),
      ev_faf_notMem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _)]
  simp only [encodeInt_mem z, not_true_eq_false, false_and, or_false, true_and]
  refine (?_ : _ ↔
      ((pi1Val (encodeInt z) = vnNat 0 ∧
          w' = ZFSet.pair (vnNat 0) (insert (pi2Val (encodeInt z)) (pi2Val (encodeInt z)))) ∨
        (pi1Val (encodeInt z) = vnNat 1 ∧
          ((pi2Val (encodeInt z) = vnNat 0 ∧ w' = encodeInt 0) ∨
            ∃ m ∈ vnOmega, pi2Val (encodeInt z) = insert m m ∧
              w' = ZFSet.pair (vnNat 1) m)))).trans ?_
  · rw [stdEv_or, stdEv_and, stdEv_and, stdEv_or, stdEv_and]
    refine or_congr
      (and_congr
        (ev_faf_eq (et_comp1 ev_pi1 (et_bvar2 w' (encodeInt z) _)) (et_const0 (dc_numeral 0) _))
        (ev_faf_eq (et_bvar1 w' _)
          (et_comp2 ev_kpair (et_const0 (dc_numeral 0) _)
            (et_comp1 ev_succ (et_comp1 ev_pi2 (et_bvar3 _ w' (encodeInt z) _))))))
      (and_congr
        (ev_faf_eq (et_comp1 ev_pi1 (et_bvar2 w' (encodeInt z) _)) (et_const0 (dc_numeral 1) _))
        (or_congr
          (and_congr
            (ev_faf_eq (et_comp1 ev_pi2 (et_bvar2 w' (encodeInt z) _)) (et_const0 (dc_numeral 0) _))
            (ev_faf_eq (et_bvar1 w' _) (et_const0 dc_integerZero _)))
          ?_))
    rw [ev_faf_bexs (et_const0 dc_isω _)]
    refine exists_congr fun m => and_congr_right fun _ => ?_
    rw [stdEv_and]
    exact and_congr
      (ev_faf_eq (et_comp1 ev_pi2 (et_bvar4 m vnOmega w' (encodeInt z) _))
        (et_comp1 ev_succ (et_bvar2 _ m _)))
      (ev_faf_eq (et_bvar3 m vnOmega w' _)
        (et_comp2 ev_kpair (et_const0 (dc_numeral 1) _) (et_bvar2 _ m _)))
  · have h01 : vnNat 0 ≠ vnNat 1 := fun h => absurd (vnNat_injective h) (by decide)
    have h10 : vnNat 1 ≠ vnNat 0 := h01.symm
    cases z with
    | ofNat k =>
      simp only [encodeInt, pi1Val_pair, pi2Val_pair, h01, false_and, or_false, true_and]
      rfl
    | negSucc k =>
      simp only [encodeInt, pi1Val_pair, pi2Val_pair, h10, false_and, false_or, true_and]
      cases k with
      | zero =>
        have hno_pred : ¬ ∃ m ∈ vnOmega, vnNat 0 = insert m m ∧ w' = ZFSet.pair (vnNat 1) m := by
          rintro ⟨m, _, hm, _⟩
          have : m ∈ vnNat 0 := hm ▸ ZFSet.mem_insert m m
          exact ZFSet.notMem_empty m this
        simp only [true_and, hno_pred, or_false]
        rfl
      | succ k =>
        have hne0 : vnNat (k + 1) ≠ vnNat 0 := fun h => absurd (vnNat_injective h) (by omega)
        simp only [hne0, false_and, false_or]
        constructor
        · rintro ⟨m, hm, hsucc, rfl⟩
          obtain ⟨r, rfl⟩ := ZFSet.mem_range.mp hm
          have hr : k + 1 = r + 1 := vnNat_injective hsucc
          have hk : r = k := by omega
          subst hk
          rfl
        · rintro rfl
          exact ⟨vnNat k, ZFSet.mem_range.mpr ⟨k, rfl⟩, rfl, rfl⟩

private lemma ev_integerPred_encode (z : ℤ) (w' : ZFSet.{0}) :
    stdEv ![w', encodeInt z] Constant14.integerPred.dfn ↔ w' = encodeInt (z - 1) := by
  unfold Constant14.integerPred.dfn
  rw [stdEv_or, stdEv_and, stdEv_and, stdEv_and]
  rw [ev_faf_mem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _),
      ev_faf_mem (et_bvar1 w' _) (et_const0 dc_integers _),
      ev_nest2 Constant14.integerSucc.dfn (et_bvar2 w' (encodeInt z) _) (et_bvar1 w' _),
      ev_faf_notMem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _)]
  simp only [encodeInt_mem z, not_true_eq_false, false_and, or_false, true_and]
  constructor
  · rintro ⟨hw', hsucc⟩
    obtain ⟨u, rfl⟩ := mem_intSet_iff.mp hw'
    rw [ev_integerSucc_encode u (encodeInt z)] at hsucc
    have hzu : z = u + 1 := encodeInt_injective hsucc
    have hu : u = z - 1 := by omega
    rw [hu]
  · rintro rfl
    refine ⟨encodeInt_mem (z - 1), ?_⟩
    rw [ev_integerSucc_encode (z - 1) (encodeInt z)]
    congr 1
    omega

/- ## Section 4: Instruction Table, Configurations, `nextStep`, `orbit`, and `halts` -/

private noncomputable def cfgSetVal (N : ℕ) : ZFSet.{0} :=
  ZFSet.prod (vnNat N) (ZFSet.prod intSet (ZFSet.funs intSet (vnNat 2)))

private lemma dc_configSet (N : ℕ) : DefinesConst (Constant14.configSet N) (cfgSetVal N) := by
  intro y
  unfold Constant14.configSet cfgSetVal
  exact ev_faf_eq (et_bvar1 y _)
    (et_comp2 ev_prod (et_const0 (dc_numeral N) _)
      (et_comp2 ev_prod (et_const0 dc_integers _)
        (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _))))

private lemma mem_cfgSetVal_iff {N : ℕ} {z : ZFSet.{0}} :
    z ∈ cfgSetVal N ↔
      ∃ (qCode : ℕ) (pos : ℤ) (g : ZFSet.{0}),
        qCode < N ∧ g ∈ ZFSet.funs intSet (vnNat 2) ∧
          z = ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g) := by
  unfold cfgSetVal
  constructor
  · intro hz
    obtain ⟨s, hs, p, hp, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨qCode, hq, rfl⟩ := mem_vnNat_iff.mp hs
    obtain ⟨w, hw, g, hg, rfl⟩ := ZFSet.mem_prod.mp hp
    obtain ⟨pos, rfl⟩ := mem_intSet_iff.mp hw
    exact ⟨qCode, pos, g, hq, hg, rfl⟩
  · rintro ⟨qCode, pos, g, hq, hg, rfl⟩
    exact ZFSet.pair_mem_prod.mpr
      ⟨vnNat_lt_mem hq, ZFSet.pair_mem_prod.mpr ⟨encodeInt_mem pos, hg⟩⟩

private def entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) : SetTheorySemisentence 1 :=
  Constant14.transitionEntry t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

private def entryVal (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ZFSet.{0} :=
  ZFSet.pair (ZFSet.pair (vnNat t.1) (vnNat t.2.1))
    (ZFSet.pair (vnNat t.2.2.1) (ZFSet.pair (vnNat t.2.2.2.1) (vnNat t.2.2.2.2)))

private lemma dc_entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) :
    DefinesConst (entryForm t) (entryVal t) := by
  unfold entryForm Constant14.transitionEntry entryVal
  exact dc_setPair (dc_setPair (dc_numeral _) (dc_numeral _))
    (dc_setTriple (dc_numeral _) (dc_numeral _) (dc_numeral _))

private def transTuples {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.ofFn fun q : Fin n =>
    List.ofFn fun sym : Fin 2 =>
      let o := Constant14.transitionCode M q sym
      (q.val, sym.val, o.1, o.2.1, o.2.2)).flatten ++
  List.ofFn fun sym : Fin 2 =>
    (n, sym.val, n, sym.val, Constant14.directionCode none)

private def instrTableVal {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ZFSet.{0} :=
  listToZFSet ((transTuples M).map entryVal)

private lemma dc_instructionTable {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst (Constant14.instructionTable M) (instrTableVal M) := by
  unfold Constant14.instructionTable instrTableVal
  have hmap : (transTuples M).map entryForm = Constant14.transitionEntries M := by
    simp [transTuples, Constant14.transitionEntries, entryForm, List.map_flatten,
      List.map_ofFn, Function.comp_def]
  rw [← hmap]
  exact dc_finiteSet_map (transTuples M) entryForm entryVal dc_entryForm

private def transLookup {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode symCode : ℕ) : ℕ × ℕ × ℕ :=
  if hq : qCode < n then
    if hs : symCode < 2 then
      Constant14.transitionCode M ⟨qCode, hq⟩ ⟨symCode, hs⟩
    else (n, 0, 1)
  else (n, symCode, 1)

private lemma transitionCode_bounds {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (q : Fin n) (sym : Fin 2) :
    let o := Constant14.transitionCode M q sym
    o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
  dsimp only [Constant14.transitionCode]
  cases M q sym with
  | none =>
    dsimp only [Constant14.directionCode]
    exact ⟨Nat.lt_succ_self n, sym.isLt, by decide⟩
  | some p =>
    rcases p with ⟨q', ⟨sym', d⟩⟩
    dsimp only
    refine ⟨?_, sym'.isLt, ?_⟩
    · cases q' with
      | none => exact Nat.lt_succ_self n
      | some qv => exact Nat.lt_succ_of_lt qv.isLt
    · cases d <;> decide

private lemma instrTableVal_funs_and_app {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    instrTableVal M ∈ ZFSet.funs
        (ZFSet.prod (vnNat (n + 1)) (vnNat 2))
        (ZFSet.prod (vnNat (n + 1)) (ZFSet.prod (vnNat 2) (vnNat 3))) ∧
      ∀ (qCode symCode : ℕ), qCode < n + 1 → symCode < 2 →
        zfcApp (instrTableVal M) (ZFSet.pair (vnNat qCode) (vnNat symCode)) =
          let o := transLookup M qCode symCode
          ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2)) := by
  have hmem_iff : ∀ p : ZFSet.{0}, p ∈ instrTableVal M ↔
      (∃ (q : Fin n) (sym : Fin 2),
        let o := Constant14.transitionCode M q sym
        p = entryVal (q.val, sym.val, o.1, o.2.1, o.2.2)) ∨
      (∃ sym : Fin 2, p = entryVal (n, sym.val, n, sym.val, 1)) := by
    intro p
    unfold instrTableVal
    rw [mem_listToZFSet, List.mem_map]
    simp only [transTuples, List.mem_append, List.mem_flatten, List.mem_ofFn,
      Constant14.directionCode]
    constructor
    · rintro ⟨t, (⟨l, ⟨q, rfl⟩, ht⟩ | ⟨sym, rfl⟩), rfl⟩
      · obtain ⟨sym, rfl⟩ := List.mem_ofFn.mp ht
        exact Or.inl ⟨q, sym, rfl⟩
      · exact Or.inr ⟨sym, rfl⟩
    · rintro (⟨q, sym, rfl⟩ | ⟨sym, rfl⟩)
      · refine ⟨_, Or.inl ⟨_, ⟨q, rfl⟩, List.mem_ofFn.mpr ⟨sym, rfl⟩⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨sym, rfl⟩, rfl⟩
  have hfuns : instrTableVal M ∈ ZFSet.funs
      (ZFSet.prod (vnNat (n + 1)) (vnNat 2))
      (ZFSet.prod (vnNat (n + 1)) (ZFSet.prod (vnNat 2) (vnNat 3))) := by
    rw [ZFSet.mem_funs, ZFSet.IsFunc]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases (hmem_iff p).mp hp with ⟨q, sym, rfl⟩ | ⟨sym, rfl⟩
      · obtain ⟨hb1, hb2, hb3⟩ := transitionCode_bounds M q sym
        exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem (Nat.lt_succ_of_lt q.isLt), vnNat_lt_mem sym.isLt⟩,
           ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem hb1,
             ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem hb2, vnNat_lt_mem hb3⟩⟩⟩
      · exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem (Nat.lt_succ_self n), vnNat_lt_mem sym.isLt⟩,
           ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem (Nat.lt_succ_self n),
             ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem sym.isLt, vnNat_lt_mem (by decide : 1 < 3)⟩⟩⟩
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hx
      obtain ⟨qCode, hq, rfl⟩ := mem_vnNat_iff.mp ha
      obtain ⟨symCode, hs, rfl⟩ := mem_vnNat_iff.mp hb
      let o := transLookup M qCode symCode
      refine ⟨ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2)), ?_, ?_⟩
      · dsimp only
        rw [hmem_iff]
        by_cases hqn : qCode < n
        · left
          refine ⟨⟨qCode, hqn⟩, ⟨symCode, hs⟩, ?_⟩
          dsimp only [o, transLookup]; rw [dif_pos hqn, dif_pos hs]; rfl
        · have hqe : qCode = n := by omega
          subst qCode
          right
          refine ⟨⟨symCode, hs⟩, ?_⟩
          dsimp only [o, transLookup]; rw [dif_neg (Nat.lt_irrefl n)]; rfl
      · intro y hy
        rcases (hmem_iff _).mp hy with ⟨q, sym, heq⟩ | ⟨sym, heq⟩
        · obtain ⟨h1, rfl⟩ := ZFSet.pair_injective heq
          obtain ⟨hq1, hs1⟩ := ZFSet.pair_injective h1
          have hqc : qCode = q.val := vnNat_injective hq1
          have hsc : symCode = sym.val := vnNat_injective hs1
          subst qCode symCode
          dsimp only [o, transLookup]
          rw [dif_pos q.isLt, dif_pos sym.isLt]
        · obtain ⟨h1, rfl⟩ := ZFSet.pair_injective heq
          obtain ⟨hq1, hs1⟩ := ZFSet.pair_injective h1
          have hqc : qCode = n := vnNat_injective hq1
          have hsc : symCode = sym.val := vnNat_injective hs1
          subst qCode symCode
          dsimp only [o, transLookup]
          rw [dif_neg (Nat.lt_irrefl n)]
  refine ⟨hfuns, fun qCode symCode hq hs => ?_⟩
  have hx : ZFSet.pair (vnNat qCode) (vnNat symCode) ∈ ZFSet.prod (vnNat (n + 1)) (vnNat 2) :=
    ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem hq, vnNat_lt_mem hs⟩
  let o := transLookup M qCode symCode
  have hmem_pair : ZFSet.pair (ZFSet.pair (vnNat qCode) (vnNat symCode))
      (ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2))) ∈ instrTableVal M := by
    rw [hmem_iff]
    by_cases hqn : qCode < n
    · left; refine ⟨⟨qCode, hqn⟩, ⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]; rw [dif_pos hqn, dif_pos hs]; rfl
    · have hqe : qCode = n := by omega
      subst qCode
      right; refine ⟨⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]; rw [dif_neg (Nat.lt_irrefl n)]; rfl
  exact zfcApp_of_mem_funs hfuns hx hmem_pair

/- ZFC-level one-step configuration function `zfcStepFn` -/

private noncomputable def zfcUpdateTape (g posSet valSet : ZFSet.{0}) : ZFSet.{0} :=
  letI : ZFSet.Definable₁ (fun w => if w = posSet then valSet else zfcApp g w) :=
    Classical.allZFSetDefinable _
  ZFSet.map (fun w => if w = posSet then valSet else zfcApp g w) intSet

private lemma zfcUpdateTape_mem_funs {g posSet valSet : ZFSet.{0}}
    (hg : g ∈ ZFSet.funs intSet (vnNat 2)) (hval : valSet ∈ vnNat 2) :
    zfcUpdateTape g posSet valSet ∈ ZFSet.funs intSet (vnNat 2) := by
  let fn : ZFSet.{0} → ZFSet.{0} := fun w => if w = posSet then valSet else zfcApp g w
  let _ : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  change ZFSet.map fn intSet ∈ ZFSet.funs intSet (vnNat 2)
  rw [ZFSet.mem_funs, ZFSet.map_isFunc]
  intro w hw
  dsimp [fn]
  split_ifs
  · exact hval
  · exact zfcApp_mem_codomain hg hw

private lemma zfcUpdateTape_app {g posSet valSet w : ZFSet.{0}}
    (hg : g ∈ ZFSet.funs intSet (vnNat 2)) (hval : valSet ∈ vnNat 2) (hw : w ∈ intSet) :
    zfcApp (zfcUpdateTape g posSet valSet) w =
      if w = posSet then valSet else zfcApp g w := by
  let fn : ZFSet.{0} → ZFSet.{0} := fun u => if u = posSet then valSet else zfcApp g u
  let _ : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  have hfuns : zfcUpdateTape g posSet valSet ∈ ZFSet.funs intSet (vnNat 2) :=
    zfcUpdateTape_mem_funs hg hval
  have hmem : ZFSet.pair w (fn w) ∈ zfcUpdateTape g posSet valSet := by
    change ZFSet.pair w (fn w) ∈ ZFSet.map fn intSet
    exact ZFSet.mem_map.mpr ⟨w, hw, rfl⟩
  exact zfcApp_of_mem_funs hfuns hw hmem

private noncomputable def decodePos (w : ZFSet.{0}) : ℤ :=
  if hw : w ∈ intSet then Classical.choose (mem_intSet_iff.mp hw) else 0

private lemma decodePos_encodeInt (p : ℤ) : decodePos (encodeInt p) = p := by
  unfold decodePos
  rw [dif_pos (encodeInt_mem p)]
  exact encodeInt_injective (Classical.choose_spec (mem_intSet_iff.mp (encodeInt_mem p))).symm

private noncomputable def zfcStepFn {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (z : ZFSet.{0}) : ZFSet.{0} :=
  if z ∈ cfgSetVal (n + 1) then
    let qSet := pi1Val z
    let posSet := pi1Val (pi2Val z)
    let g := pi2Val (pi2Val z)
    let symSet := zfcApp g posSet
    let t := zfcApp (instrTableVal M) (ZFSet.pair qSet symSet)
    let qNext := pi1Val t
    let wrSet := pi1Val (pi2Val t)
    let dirSet := pi2Val (pi2Val t)
    let posVal := decodePos posSet
    let posNext : ZFSet.{0} :=
      if dirSet = vnNat 0 then encodeInt (posVal - 1)
      else if dirSet = vnNat 1 then encodeInt posVal
      else encodeInt (posVal + 1)
    let gNext := zfcUpdateTape g posSet wrSet
    ZFSet.pair qNext (ZFSet.pair posNext gNext)
  else ∅

private lemma zfcStepFn_of_cfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode : ℕ) (pos : ℤ) (g : ZFSet.{0})
    (hq : qCode < n + 1) (hg : g ∈ ZFSet.funs intSet (vnNat 2))
    (symCode : ℕ) (hs : symCode < 2) (hsym : zfcApp g (encodeInt pos) = vnNat symCode) :
    let o := transLookup M qCode symCode
    let pos' : ℤ := if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1
    zfcStepFn M (ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g)) =
      ZFSet.pair (vnNat o.1)
        (ZFSet.pair (encodeInt pos') (zfcUpdateTape g (encodeInt pos) (vnNat o.2.1))) := by
  let z := ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g)
  have hz : z ∈ cfgSetVal (n + 1) := mem_cfgSetVal_iff.mpr ⟨qCode, pos, g, hq, hg, rfl⟩
  unfold zfcStepFn
  rw [if_pos hz]
  dsimp only
  have hp1 : pi1Val z = vnNat qCode := pi1Val_pair _ _
  have hp2 : pi2Val z = ZFSet.pair (encodeInt pos) g := pi2Val_pair _ _
  have hpos : pi1Val (pi2Val z) = encodeInt pos := by rw [hp2, pi1Val_pair]
  have hgv : pi2Val (pi2Val z) = g := by rw [hp2, pi2Val_pair]
  obtain ⟨_, happ⟩ := instrTableVal_funs_and_app M
  let o := transLookup M qCode symCode
  have ht : zfcApp (instrTableVal M)
      (ZFSet.pair (pi1Val z) (zfcApp (pi2Val (pi2Val z)) (pi1Val (pi2Val z)))) =
      ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2)) := by
    rw [hp1, hgv, hpos, hsym]
    exact happ qCode symCode hq hs
  rw [ht, pi1Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, hpos, hgv, decodePos_encodeInt]
  congr 1; congr 1
  have hd0 : (vnNat o.2.2 = vnNat 0) ↔ (o.2.2 = 0) := vnNat_injective.eq_iff
  have hd1 : (vnNat o.2.2 = vnNat 1) ↔ (o.2.2 = 1) := vnNat_injective.eq_iff
  simp only [hd0, hd1]
  dsimp only [o]
  split_ifs <;> rfl

private lemma zfcStepFn_mem_cfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    {z : ZFSet.{0}} (hz : z ∈ cfgSetVal (n + 1)) :
    zfcStepFn M z ∈ cfgSetVal (n + 1) := by
  obtain ⟨qCode, pos, g, hq, hg, rfl⟩ := mem_cfgSetVal_iff.mp hz
  have hsym_mem : zfcApp g (encodeInt pos) ∈ vnNat 2 :=
    zfcApp_mem_codomain hg (encodeInt_mem pos)
  obtain ⟨symCode, hs, hsym⟩ := mem_vnNat_iff.mp hsym_mem
  rw [zfcStepFn_of_cfg M qCode pos g hq hg symCode hs hsym]
  let o := transLookup M qCode symCode
  have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
    dsimp only [o, transLookup]
    by_cases hqn : qCode < n
    · rw [dif_pos hqn, dif_pos hs]
      exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
    · rw [dif_neg hqn]
      dsimp only
      exact ⟨Nat.lt_succ_self n, hs, by decide⟩
  exact mem_cfgSetVal_iff.mpr
    ⟨o.1, if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1,
     zfcUpdateTape g (encodeInt pos) (vnNat o.2.1),
     hob.1, zfcUpdateTape_mem_funs hg (vnNat_lt_mem hob.2.1), rfl⟩

private lemma ev_nextConfig_iff {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (z' z : ZFSet.{0}) :
    stdEv ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) ↔
      z ∈ cfgSetVal (n + 1) ∧ z' = zfcStepFn M z := by
  unfold Constant14.nextConfig
  rw [stdEv_and, stdEv_and]
  rw [ev_faf_mem (et_bvar2 z' z _) (et_const0 (dc_configSet (n + 1)) _),
      ev_faf_mem (et_bvar1 z' _) (et_const0 (dc_configSet (n + 1)) _)]
  by_cases hz : z ∈ cfgSetVal (n + 1)
  · simp only [hz, true_and]
    obtain ⟨qCode, pos, g, hq, hg, rfl⟩ := mem_cfgSetVal_iff.mp hz
    let z0 := ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g)
    have hsym_mem : zfcApp g (encodeInt pos) ∈ vnNat 2 :=
      zfcApp_mem_codomain hg (encodeInt_mem pos)
    obtain ⟨symCode, hs, hsym⟩ := mem_vnNat_iff.mp hsym_mem
    let o := transLookup M qCode symCode
    have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
      dsimp only [o, transLookup]
      by_cases hqn : qCode < n
      · rw [dif_pos hqn, dif_pos hs]
        exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
      · rw [dif_neg hqn]
        dsimp only
        exact ⟨Nat.lt_succ_self n, hs, by decide⟩
    let tVal := ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2))
    let pos' : ℤ := if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1
    have hstep_val := zfcStepFn_of_cfg M qCode pos g hq hg symCode hs hsym
    change zfcStepFn M z0 = ZFSet.pair (vnNat o.1)
      (ZFSet.pair (encodeInt pos') (zfcUpdateTape g (encodeInt pos) (vnNat o.2.1))) at hstep_val
    obtain ⟨_, happ⟩ := instrTableVal_funs_and_app M
    have htVal_eq : zfcApp (instrTableVal M)
        (ZFSet.pair (pi1Val z0) (zfcApp (pi2Val (pi2Val z0)) (pi1Val (pi2Val z0)))) = tVal := by
      dsimp [z0, tVal]
      rw [pi1Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, hsym]
      exact happ qCode symCode hq hs
    rw [stdEv_exs]
    refine (and_congr Iff.rfl (exists_congr fun t => (?_ : _ ↔
        (t = tVal ∧
         pi1Val z' = pi1Val t ∧
         ((pi2Val (pi2Val t) = vnNat 0 ∧
             stdEv ![pi1Val (pi2Val z'), pi1Val (pi2Val z0)] Constant14.integerPred.dfn) ∨
           (pi2Val (pi2Val t) = vnNat 1 ∧ pi1Val (pi2Val z') = pi1Val (pi2Val z0)) ∨
           (pi2Val (pi2Val t) = vnNat 2 ∧
             stdEv ![pi1Val (pi2Val z'), pi1Val (pi2Val z0)] Constant14.integerSucc.dfn)) ∧
         zfcApp (pi2Val (pi2Val z')) (pi1Val (pi2Val z0)) = pi1Val (pi2Val t) ∧
         ∀ k ∈ intSet, k ≠ pi1Val (pi2Val z0) →
           zfcApp (pi2Val (pi2Val z')) k = zfcApp (pi2Val (pi2Val z0)) k)))).trans ?_
    · rw [stdEv_and, stdEv_and, stdEv_and, stdEv_and]
      refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
      · rw [ev_faf_eq (et_bvar1 t _)
          (et_comp2 ev_value (et_const0 (dc_instructionTable M) _)
            (et_comp2 ev_kpair
              (et_comp1 ev_pi1 (et_bvar4 _ t z' z0 _))
              (et_comp2 ev_value
                (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar4 _ t z' z0 _)))
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar4 _ t z' z0 _)))))),
          htVal_eq]
      · exact ev_faf_eq
          (et_comp1 ev_pi1 (et_bvar2 t z' _))
          (et_comp1 ev_pi1 (et_bvar2 _ t _))
      · rw [stdEv_or, stdEv_or, stdEv_and, stdEv_and, stdEv_and]
        refine or_congr
          (and_congr
            (ev_faf_eq (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar1 t _)))
              (et_const0 (dc_numeral 0) _))
            (ev_nest2 Constant14.integerPred.dfn
              (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
              (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar3 t z' z0 _)))))
          (or_congr
            (and_congr
              (ev_faf_eq (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar1 t _)))
                (et_const0 (dc_numeral 1) _))
              (ev_faf_eq
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar4 _ t z' z0 _)))))
            (and_congr
              (ev_faf_eq (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar1 t _)))
                (et_const0 (dc_numeral 2) _))
              (ev_nest2 Constant14.integerSucc.dfn
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar3 t z' z0 _))))))
      · exact ev_faf_eq
          (et_comp2 ev_value
            (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
            (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar3 t z' z0 _))))
          (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 _ t _)))
      · rw [ev_faf_ball (et_const0 dc_integers _)]
        refine forall₂_congr fun k _ => ?_
        rw [stdEv_imp]
        exact imp_congr
          (ev_faf_ne (et_bvar1 k _)
            (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar6 _ k intSet t z' z0 _))))
          (ev_faf_eq
            (et_comp2 ev_value
              (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar4 k intSet t z' _)))
              (et_bvar1 k _))
            (et_comp2 ev_value
              (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar6 _ k intSet t z' z0 _)))
              (et_bvar2 _ k _)))
    · constructor
      · rintro ⟨hz', t, rfl, hq_eq, hdir, hwr, hrest⟩
        obtain ⟨q2, pos2, g2, _, hg2, rfl⟩ := mem_cfgSetVal_iff.mp hz'
        dsimp [z0, tVal] at hq_eq hdir hwr hrest
        rw [pi1Val_pair, pi1Val_pair] at hq_eq
        rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair] at hdir
        rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair] at hwr
        simp only [pi2Val_pair, pi1Val_pair] at hrest
        rw [hstep_val, hq_eq]
        congr 1; congr 1
        · have hd2 := hob.2.2
          interval_cases hdv : o.2.2
          · have h01 : vnNat 0 ≠ vnNat 1 := fun h => absurd (vnNat_injective h) (by decide)
            have h02 : vnNat 0 ≠ vnNat 2 := fun h => absurd (vnNat_injective h) (by decide)
            simp only [true_and, h01, h02, false_and, or_false] at hdir
            rw [ev_integerPred_encode] at hdir
            dsimp [pos']; rw [hdv]; simpa using hdir
          · have h10 : vnNat 1 ≠ vnNat 0 := fun h => absurd (vnNat_injective h) (by decide)
            have h12 : vnNat 1 ≠ vnNat 2 := fun h => absurd (vnNat_injective h) (by decide)
            simp only [true_and, h10, h12, false_and, false_or, or_false] at hdir
            dsimp [pos']; rw [hdv]; simpa using hdir
          · have h20 : vnNat 2 ≠ vnNat 0 := fun h => absurd (vnNat_injective h) (by decide)
            have h21 : vnNat 2 ≠ vnNat 1 := fun h => absurd (vnNat_injective h) (by decide)
            simp only [true_and, h20, h21, false_and, false_or] at hdir
            rw [ev_integerSucc_encode] at hdir
            dsimp [pos']; rw [hdv]; simpa using hdir
        · refine funs_ext hg2 (zfcUpdateTape_mem_funs hg (vnNat_lt_mem hob.2.1)) fun k hk => ?_
          rw [zfcUpdateTape_app hg (vnNat_lt_mem hob.2.1) hk]
          by_cases hkp : k = encodeInt pos
          · rw [if_pos hkp, hkp, hwr]
          · rw [if_neg hkp, hrest k hk hkp]
      · rintro rfl
        refine ⟨zfcStepFn_mem_cfg M hz, tVal, rfl, ?_, ?_, ?_, ?_⟩
        · rw [hstep_val]; dsimp [tVal]; rw [pi1Val_pair, pi1Val_pair]
        · rw [hstep_val]; dsimp [z0, tVal]
          rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair]
          have hd2 := hob.2.2
          interval_cases hdv : o.2.2
          · left; refine ⟨rfl, ?_⟩
            rw [ev_integerPred_encode]; dsimp [pos']; rw [hdv]; rfl
          · right; left; refine ⟨rfl, ?_⟩
            dsimp [pos']; rw [hdv]; rfl
          · right; right; refine ⟨rfl, ?_⟩
            rw [ev_integerSucc_encode]; dsimp [pos']; rw [hdv]; rfl
        · rw [hstep_val]; dsimp [z0, tVal]
          rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair]
          rw [zfcUpdateTape_app hg (vnNat_lt_mem hob.2.1) (encodeInt_mem pos), if_pos rfl]
        · intro k hk hne
          dsimp [z0] at hne
          rw [pi2Val_pair, pi1Val_pair] at hne
          rw [hstep_val]; dsimp [z0]
          rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi2Val_pair]
          rw [zfcUpdateTape_app hg (vnNat_lt_mem hob.2.1) hk, if_neg hne]
  · simp [hz]

private noncomputable def nextStepVal {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    ZFSet.{0} :=
  letI : ZFSet.Definable₁ (zfcStepFn M) := Classical.allZFSetDefinable _
  ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1))

private lemma nextStepVal_funs_and_app {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    nextStepVal M ∈ ZFSet.funs (cfgSetVal (n + 1)) (cfgSetVal (n + 1)) ∧
      ∀ z ∈ cfgSetVal (n + 1), zfcApp (nextStepVal M) z = zfcStepFn M z := by
  let _ : ZFSet.Definable₁ (zfcStepFn M) := Classical.allZFSetDefinable _
  have hfuns : nextStepVal M ∈ ZFSet.funs (cfgSetVal (n + 1)) (cfgSetVal (n + 1)) := by
    change ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1)) ∈ _
    rw [ZFSet.mem_funs, ZFSet.map_isFunc]
    exact fun _ hz => zfcStepFn_mem_cfg M hz
  refine ⟨hfuns, fun z hz => ?_⟩
  have hmem : ZFSet.pair z (zfcStepFn M z) ∈ nextStepVal M := by
    change ZFSet.pair z (zfcStepFn M z) ∈ ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1))
    exact ZFSet.mem_map.mpr ⟨z, hz, rfl⟩
  exact zfcApp_of_mem_funs hfuns hz hmem

private lemma dc_nextStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) (nextStepVal M) := by
  let _ : ZFSet.Definable₁ (zfcStepFn M) := Classical.allZFSetDefinable _
  intro p
  unfold Constant14.nextStep
  change stdEv ![p] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ e : ZFSet.{0}, e ∈ p ↔ e ∈ nextStepVal M).trans
    ⟨fun h => ZFSet.ext h, fun h e => by rw [h]⟩
  refine forall_congr' fun e => ?_
  rw [stdEv_iff]
  refine iff_congr (ev_faf_mem (et_bvar1 e _) (et_bvar3 _ e p _)) ?_
  rw [ev_faf_bexs (et_const0 (dc_configSet (n + 1)) _)]
  refine (?_ : _ ↔ ∃ z ∈ cfgSetVal (n + 1),
      ∃ z' ∈ cfgSetVal (n + 1), e = ZFSet.pair z z' ∧ z' = zfcStepFn M z).trans ?_
  · refine exists_congr fun z => and_congr_right fun hz => ?_
    rw [ev_faf_bexs (et_const0 (dc_configSet (n + 1)) _)]
    refine exists_congr fun z' => and_congr_right fun _ => ?_
    rw [stdEv_and]
    rw [ev_faf_eq (et_bvar5 z' _ z _ e _)
          (et_comp2 ev_kpair (et_bvar4 _ z' _ z _) (et_bvar2 _ z' _)),
        ev_nest2 (Constant14.nextConfig (n + 1) (Constant14.instructionTable M))
          (et_bvar1 z' _) (et_bvar3 z' _ z _),
        ev_nextConfig_iff M z' z]
    exact and_congr Iff.rfl ⟨And.right, fun h => ⟨hz, h⟩⟩
  · change _ ↔ e ∈ ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1))
    rw [ZFSet.mem_map]
    constructor
    · rintro ⟨z, hz, z', _, rfl, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, zfcStepFn M z, zfcStepFn_mem_cfg M hz, rfl, rfl⟩

/- ## Section 5: Encoded Lean Configurations, `orbit`, and Final Contradiction -/

private noncomputable def encodeTape (T : Tape (Fin 2)) (pos : ℤ) : ZFSet.{0} :=
  let fn : ZFSet.{0} → ZFSet.{0} := fun w => vnNat (T.nth (decodePos w - pos)).val
  letI : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  ZFSet.map fn intSet

private lemma encodeTape_funs_and_app (T : Tape (Fin 2)) (pos : ℤ) :
    encodeTape T pos ∈ ZFSet.funs intSet (vnNat 2) ∧
      ∀ m : ℤ, zfcApp (encodeTape T pos) (encodeInt m) = vnNat (T.nth (m - pos)).val := by
  let fn : ZFSet.{0} → ZFSet.{0} := fun w => vnNat (T.nth (decodePos w - pos)).val
  let _ : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  have hfn_eq (m : ℤ) : fn (encodeInt m) = vnNat (T.nth (m - pos)).val := by
    dsimp [fn]
    rw [decodePos_encodeInt]
  have hfuns : encodeTape T pos ∈ ZFSet.funs intSet (vnNat 2) := by
    change ZFSet.map fn intSet ∈ ZFSet.funs intSet (vnNat 2)
    rw [ZFSet.mem_funs, ZFSet.map_isFunc]
    intro w hw
    obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
    rw [hfn_eq m]
    exact vnNat_lt_mem (T.nth (m - pos)).isLt
  refine ⟨hfuns, fun m => ?_⟩
  have hmem : ZFSet.pair (encodeInt m) (fn (encodeInt m)) ∈ encodeTape T pos := by
    change ZFSet.pair (encodeInt m) (fn (encodeInt m)) ∈ ZFSet.map fn intSet
    exact ZFSet.mem_map.mpr ⟨encodeInt m, encodeInt_mem m, rfl⟩
  rw [zfcApp_of_mem_funs hfuns (encodeInt_mem m) hmem, hfn_eq m]

private lemma blank_tape_nth (i : ℤ) : (Tape.mk₁ ([] : List (Fin 2))).nth i = 0 := by
  cases i with
  | ofNat k =>
    cases k <;> simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]
  | negSucc k =>
    simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]

private lemma dc_emptyTape :
    DefinesConst Constant14.emptyTape (encodeTape (Tape.mk₁ []) 0) := by
  intro f
  unfold Constant14.emptyTape
  rw [stdEv_and]
  rw [ev_faf_mem (et_bvar1 f _)
        (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _)),
      ev_faf_ball (et_const0 dc_integers _)]
  refine (and_congr Iff.rfl (forall₂_congr fun i _ =>
      (?_ : _ ↔ zfcApp f i = vnNat 0))).trans ?_
  · exact ev_faf_eq
      (et_comp2 ev_value (et_bvar3 i intSet f _) (et_bvar1 i _))
      (et_const0 (dc_numeral 0) _)
  · obtain ⟨he_funs, he_app⟩ := encodeTape_funs_and_app (Tape.mk₁ []) 0
    constructor
    · rintro ⟨hf, hall⟩
      refine funs_ext hf he_funs fun w hw => ?_
      obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
      rw [hall (encodeInt m) hw, he_app m, blank_tape_nth]
      rfl
    · rintro rfl
      refine ⟨he_funs, fun w hw => ?_⟩
      obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
      rw [he_app m, blank_tape_nth]
      rfl

private abbrev ExtCfg (n : ℕ) := Option (Fin n) × ℤ × Tape (Fin 2)

private def extInit (n : ℕ) [NeZero n] : ExtCfg n :=
  (some 0, 0, Tape.mk₁ [])

private def extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ExtCfg n → ExtCfg n
  | (none, pos, T) => (none, pos, T)
  | (some q, pos, T) =>
    match M q T.head with
    | none => (none, pos, T)
    | some (q', Stmt.write sym d) =>
      let pos' := match d with
        | Dir.left => pos - 1
        | Dir.right => pos + 1
      (q', pos', (T.write sym).move d)

private noncomputable def encodeExtCfg {n : ℕ} (c : ExtCfg n) : ZFSet.{0} :=
  ZFSet.pair (vnNat (Constant14.stateCode c.1))
    (ZFSet.pair (encodeInt c.2.1) (encodeTape c.2.2 c.2.1))

private lemma encodeExtCfg_mem {n : ℕ} (c : ExtCfg n) :
    encodeExtCfg c ∈ cfgSetVal (n + 1) := by
  refine mem_cfgSetVal_iff.mpr ⟨Constant14.stateCode c.1, c.2.1, encodeTape c.2.2 c.2.1, ?_,
    (encodeTape_funs_and_app c.2.2 c.2.1).1, rfl⟩
  cases c.1 with
  | none => exact Nat.lt_succ_self n
  | some q => exact Nat.lt_succ_of_lt q.isLt

private lemma dc_initialConfig (n : ℕ) [NeZero n] :
    DefinesConst Constant14.initialConfig (encodeExtCfg (extInit n)) := by
  intro z
  unfold Constant14.initialConfig
  rw [ev_faf_eq (et_bvar1 z _)
    (et_comp2 ev_kpair (et_const0 (dc_numeral 0) _)
      (et_comp2 ev_kpair (et_const0 dc_integerZero _) (et_const0 dc_emptyTape _)))]
  rfl

private lemma zfcStepFn_encodeExtCfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (c : ExtCfg n) :
    zfcStepFn M (encodeExtCfg c) = encodeExtCfg (extStep M c) := by
  rcases c with ⟨qOpt, pos, T⟩
  obtain ⟨hg, happ⟩ := encodeTape_funs_and_app T pos
  have hsym : zfcApp (encodeTape T pos) (encodeInt pos) = vnNat T.head.val := by
    have h := happ pos
    rw [sub_self] at h
    exact h
  cases qOpt with
  | none =>
    have hstep := zfcStepFn_of_cfg M n pos (encodeTape T pos) (Nat.lt_succ_self n) hg
      T.head.val T.head.isLt hsym
    dsimp only [encodeExtCfg, Constant14.stateCode] at hstep
    dsimp only [encodeExtCfg, extStep, Constant14.stateCode]
    rw [hstep]
    have hlu : transLookup M n T.head.val = (n, T.head.val, 1) := by
      unfold transLookup; rw [dif_neg (Nat.lt_irrefl n)]
    rw [hlu]
    have h10 : (1 : ℕ) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    congr 1; congr 1
    refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem T.head.isLt)) hg fun w hw => ?_
    obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
    rw [zfcUpdateTape_app hg (vnNat_lt_mem T.head.isLt) hw]
    by_cases hmp : m = pos
    · subst hmp
      rw [if_pos rfl, happ m, sub_self]; rfl
    · have hne : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
      rw [if_neg hne]
  | some q =>
    have hstep := zfcStepFn_of_cfg M q.val pos (encodeTape T pos) (Nat.lt_succ_of_lt q.isLt) hg
      T.head.val T.head.isLt hsym
    dsimp only [encodeExtCfg, Constant14.stateCode] at hstep
    change zfcStepFn M (ZFSet.pair (vnNat q.val) (ZFSet.pair (encodeInt pos) (encodeTape T pos))) =
      encodeExtCfg (extStep M (some q, pos, T))
    rw [hstep]
    have hlu : transLookup M q.val T.head.val = Constant14.transitionCode M q T.head := by
      unfold transLookup
      rw [dif_pos q.isLt, dif_pos T.head.isLt]
    rw [hlu]
    cases hM : M q T.head with
    | none =>
      rw [Constant14.transitionCode, extStep, hM]
      dsimp only [encodeExtCfg, Constant14.directionCode, Constant14.stateCode]
      refine congrArg (ZFSet.pair _) (congrArg₂ ZFSet.pair rfl ?_)
      refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem T.head.isLt)) hg fun w hw => ?_
      obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
      rw [zfcUpdateTape_app hg (vnNat_lt_mem T.head.isLt) hw]
      by_cases hmp : m = pos
      · subst hmp; rw [if_pos rfl, happ m, sub_self]; rfl
      · have hne : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
        rw [if_neg hne]
    | some pairOut =>
      rcases pairOut with ⟨q', ⟨sym, d⟩⟩
      cases d with
      | left =>
        rw [Constant14.transitionCode, extStep, hM]
        dsimp only [encodeExtCfg, Constant14.directionCode]
        refine congrArg (ZFSet.pair _) (congrArg₂ ZFSet.pair rfl ?_)
        obtain ⟨hg', happ'⟩ := encodeTape_funs_and_app ((T.write sym).move Dir.left) (pos - 1)
        refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem sym.isLt)) hg' fun w hw => ?_
        obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
        rw [zfcUpdateTape_app hg (vnNat_lt_mem sym.isLt) hw, happ' m, Tape.move_left_nth]
        have hidx : m - (pos - 1) - 1 = m - pos := by omega
        rw [hidx, Tape.write_nth]
        by_cases hmp : m = pos
        · subst hmp; rw [if_pos rfl, sub_self, if_pos rfl]
        · have hne1 : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
          have hne2 : m - pos ≠ 0 := by omega
          rw [if_neg hne1, if_neg hne2, happ m]
      | right =>
        rw [Constant14.transitionCode, extStep, hM]
        dsimp only [encodeExtCfg, Constant14.directionCode]
        refine congrArg (ZFSet.pair _) (congrArg₂ ZFSet.pair rfl ?_)
        obtain ⟨hg', happ'⟩ := encodeTape_funs_and_app ((T.write sym).move Dir.right) (pos + 1)
        refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem sym.isLt)) hg' fun w hw => ?_
        obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
        rw [zfcUpdateTape_app hg (vnNat_lt_mem sym.isLt) hw, happ' m, Tape.move_right_nth]
        have hidx : m - (pos + 1) + 1 = m - pos := by omega
        rw [hidx, Tape.write_nth]
        by_cases hmp : m = pos
        · subst hmp; rw [if_pos rfl, sub_self, if_pos rfl]
        · have hne1 : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
          have hne2 : m - pos ≠ 0 := by omega
          rw [if_neg hne1, if_neg hne2, happ m]

private lemma iterate_nextStepVal_eq {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    (zfcApp (nextStepVal M))^[k] (encodeExtCfg (extInit n)) =
      encodeExtCfg ((extStep M)^[k] (extInit n)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    obtain ⟨_, happ⟩ := nextStepVal_funs_and_app M
    rw [happ _ (encodeExtCfg_mem _), zfcStepFn_encodeExtCfg]

private lemma ev_orbit_range {f x0 : ZFSet.{0}}
    (hfunc : ∃ X Y : ZFSet.{0}, f ∈ ZFSet.funs X Y) :
    stdEv ![ZFSet.range (fun k : ℕ => (zfcApp f)^[k] x0), f, x0] Constant14.orbit := by
  let O := ZFSet.range (fun k : ℕ => (zfcApp f)^[k] x0)
  unfold Constant14.orbit
  rw [stdEv_and]
  refine ⟨?_, ?_⟩
  · rw [ev_nest1 SetTheory.IsFunction.dfn (et_bvar2 O f _), ev_IsFunction]
    exact hfunc
  · rw [stdEv_all]
    intro z
    rw [stdEv_iff]
    rw [ev_faf_mem (et_bvar1 z _) (et_bvar3 _ z O _)]
    rw [stdEv_all]
    have hO_iff : z ∈ O ↔ ∀ A : ZFSet.{0}, (x0 ∈ A ∧ ∀ y ∈ A, zfcApp f y ∈ A) → z ∈ A := by
      constructor
      · intro hzO A ⟨hx0, hclosed⟩
        obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hzO
        clear hzO
        induction k with
        | zero => exact hx0
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hclosed _ ih
      · intro hall
        refine hall O ⟨ZFSet.mem_range.mpr ⟨0, rfl⟩, ?_⟩
        intro y hy
        obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hy
        exact ZFSet.mem_range.mpr ⟨k + 1, Function.iterate_succ_apply' _ k x0⟩
    rw [hO_iff]
    symm
    refine forall_congr' fun A => ?_
    rw [stdEv_imp, stdEv_and]
    refine imp_congr (and_congr ?_ ?_)
      (ev_faf_mem (et_bvar2 A z _) (et_bvar2 _ A _))
    · exact ev_faf_mem (et_bvar5 A z O f x0 _) (et_bvar2 _ A _)
    · rw [ev_faf_ball (et_bvar1 A _)]
      refine forall₂_congr fun y _ => ?_
      exact ev_faf_mem
        (et_comp2 ev_value (et_bvar6 y A A z O f _) (et_bvar1 y _))
        (et_bvar4 _ y A A _)

private lemma multiStep_agrees_with_extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    ∀ (k : ℕ) (qk : Fin n) (Tk : Tape (Fin 2)),
      M.multiStep (Machine.init []) k = some ⟨some qk, Tk⟩ →
        ((extStep M)^[k] (extInit n)).1 = some qk ∧
          ((extStep M)^[k] (extInit n)).2.2 = Tk := by
  intro k
  induction k with
  | zero =>
    intro qk Tk h0
    simp only [Machine.multiStep_zero, Machine.init, Fin.default_eq_zero, Option.some.injEq,
      Cfg.mk.injEq] at h0
    rcases h0 with ⟨hq, hT⟩
    subst hq hT
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro qk1 Tk1 hsucc
    rw [Machine.multiStep_succ] at hsucc
    cases hmk : M.multiStep (Machine.init []) k with
    | none =>
      rw [hmk] at hsucc; simp at hsucc
    | some cfg =>
      rw [hmk, Option.bind_some] at hsucc
      rcases cfg with ⟨qOpt, Tk⟩
      cases qOpt with
      | none =>
        simp [Machine.step] at hsucc
      | some qk =>
        obtain ⟨hq_ih, hT_ih⟩ := ih qk Tk hmk
        simp only [Machine.step] at hsucc
        cases hMq : M qk Tk.head with
        | none =>
          rw [hMq] at hsucc; simp at hsucc
        | some out =>
          rw [hMq, Option.map_some, Option.some.injEq] at hsucc
          rcases out with ⟨qNext, ⟨sym, d⟩⟩
          injection hsucc with hqN hTN
          subst hqN hTN
          rw [Function.iterate_succ_apply']
          rcases hext : (extStep M)^[k] (extInit n) with ⟨c1, posk, cT⟩
          rw [hext] at hq_ih hT_ih
          dsimp only at hq_ih hT_ih
          subst hq_ih hT_ih
          simp [extStep, hMq]

private lemma not_stdEv_halts {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (hM : ¬ M.IsHalting) :
    ¬ stdEv (Fin.elim0 : Fin 0 → ZFSet.{0}) (Constant14.halts M) := by
  intro hhalts
  rw [stdEv_e0 (Fin.elim0 : Fin 0 → ZFSet.{0}) ![]] at hhalts
  unfold Constant14.halts at hhalts
  rw [ev_faf_bexs (et_const0 dc_integers ![])] at hhalts
  obtain ⟨m, _, hm_body⟩ := hhalts
  rw [ev_faf_bexs
    (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _))] at hm_body
  obtain ⟨g, _, hg_body⟩ := hm_body
  let target := ZFSet.pair (vnNat n) (ZFSet.pair m g)
  let Fstep := nextStepVal M
  let x0 := encodeExtCfg (extInit n)
  let O := ZFSet.range (fun k : ℕ => (zfcApp Fstep)^[k] x0)
  have htarget : EvalTermAt (g :> ZFSet.funs intSet (vnNat 2) :> m :> intSet :> ![])
      (Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
        (Semiformula.nestFormulaeFunc (Constant14.numeral n) ![] :>
          Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
            (op(=).operator (#0 :> #3 :> ![]) :> op(=).operator (#0 :> #1 :> ![]) :> ![]) :> ![]))
      target :=
    et_comp2 ev_kpair (et_const0 (dc_numeral n) _)
      (et_comp2 ev_kpair (et_bvar3 g _ m _) (et_bvar1 g _))
  unfold stdEv at hg_body
  rw [ev_all'] at hg_body
  have hv1 := (ev_imp' _ _ _ _).mp (hg_body target) ((htarget target).mpr rfl)
  rw [ev_all'] at hv1
  have horbit_nest : stdEv (O :> target :> g :> ZFSet.funs intSet (vnNat 2) :> m :> intSet :> ![])
      (Semiformula.nestFormulaeFunc Constant14.orbit
        (Semiformula.nestFormulaeFunc (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) ![] :>
          Semiformula.nestFormulaeFunc Constant14.initialConfig ![] :> ![])) := by
    rw [ev_nestFunc2_raw Constant14.orbit
      (et_const0 (dc_nextStep M) _) (et_const0 (dc_initialConfig n) _) O]
    exact ev_orbit_range ⟨cfgSetVal (n + 1), cfgSetVal (n + 1), (nextStepVal_funs_and_app M).1⟩
  have hmem_O := (ev_imp' _ _ _ _).mp (hv1 O) horbit_nest
  rw [ev_mem'] at hmem_O
  have htarget_in_O : target ∈ O := by simpa [tval_bvar] using hmem_O
  obtain ⟨k, hk⟩ := ZFSet.mem_range.mp htarget_in_O
  rw [iterate_nextStepVal_eq M k] at hk
  dsimp [encodeExtCfg, target] at hk
  obtain ⟨hq_eq, _⟩ := ZFSet.pair_injective hk
  have hcode_eq : Constant14.stateCode ((extStep M)^[k] (extInit n)).1 = n :=
    vnNat_injective hq_eq
  have hnot_after : ¬ M.HaltsAfter (Machine.init []) k :=
    fun ha => hM ((Machine.isHalting_iff_exists_haltsAt M).mpr ⟨k, ha⟩)
  obtain ⟨qk, Tk, hms⟩ := Machine.exists_of_not_haltsAfter M (Machine.init []) k hnot_after
  obtain ⟨hstate, _⟩ := multiStep_agrees_with_extStep M k qk Tk hms
  rw [hstate] at hcode_eq
  dsimp [Constant14.stateCode] at hcode_eq
  exact absurd hcode_eq (Nat.ne_of_lt qk.isLt)


end C14UpperH1Proof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R2.H1.lean (via LTS Wiki)
-- Credit: @GusEllerm

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14

namespace OMA.P_Constant14_c14_upper_bound_R2_H1

-- ## Layer 1: Syntax helpers and Tarski semantics for `ℒₛₑₜ`

private lemma mem_atom_iff {α : Type*} {x a : α} : x ∈ Multiset.atom a ↔ x = a :=
  Multiset.mem_singleton

private lemma atom_eq_singleton {α : Type*} (a : α) : Multiset.atom a = {a} := rfl

private lemma rew_neg {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    (ω ▹ (∼φ)) = ∼(ω ▹ φ) :=
  (Semiformula.rew ω).map_neg' φ

private def evalTerm {V : Type*} {ξ : Type*} {n : ℕ}
    (b : Fin n → V) (e : ξ → V) : Semiterm ℒₛₑₜ ξ n → V
  | .bvar i => b i
  | .fvar x => e x
  | .func f _ => f.elim

private def evalForm {V : Type*} {ξ : Type*} (eqR memR : V → V → Prop) :
    {n : ℕ} → (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop
  | _, _, _, .verum => True
  | _, _, _, .falsum => False
  | _, b, e, .rel .eq v => eqR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .rel .mem v => memR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .nrel .eq v => ¬ eqR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .nrel .mem v => ¬ memR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .and φ ψ => evalForm eqR memR b e φ ∧ evalForm eqR memR b e ψ
  | _, b, e, .or φ ψ => evalForm eqR memR b e φ ∨ evalForm eqR memR b e ψ
  | _, b, e, .all φ => ∀ x : V, evalForm eqR memR (x :> b) e φ
  | _, b, e, .exs φ => ∃ x : V, evalForm eqR memR (x :> b) e φ

private lemma evalForm_neg {V ξ : Type*} (eqR memR : V → V → Prop) :
    ∀ {n : ℕ} (b : Fin n → V) (e : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      evalForm eqR memR b e (∼φ) ↔ ¬ evalForm eqR memR b e φ
  | _, _, _, .verum => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .falsum => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .rel .eq _ => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .rel .mem _ => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .nrel .eq _ => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, .nrel .mem _ => by simp [evalForm, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, b, e, .and φ ψ => by
    change evalForm eqR memR b e (∼φ) ∨ evalForm eqR memR b e (∼ψ) ↔
      ¬ (evalForm eqR memR b e φ ∧ evalForm eqR memR b e ψ)
    rw [evalForm_neg eqR memR b e φ, evalForm_neg eqR memR b e ψ]
    tauto
  | _, b, e, .or φ ψ => by
    change evalForm eqR memR b e (∼φ) ∧ evalForm eqR memR b e (∼ψ) ↔
      ¬ (evalForm eqR memR b e φ ∨ evalForm eqR memR b e ψ)
    rw [evalForm_neg eqR memR b e φ, evalForm_neg eqR memR b e ψ]
    tauto
  | _, b, e, .all φ => by
    change (∃ x, evalForm eqR memR (x :> b) e (∼φ)) ↔ ¬ (∀ x, evalForm eqR memR (x :> b) e φ)
    simp only [evalForm_neg eqR memR _ e φ, not_forall]
  | _, b, e, .exs φ => by
    change (∀ x, evalForm eqR memR (x :> b) e (∼φ)) ↔ ¬ (∃ x, evalForm eqR memR (x :> b) e φ)
    simp only [evalForm_neg eqR memR _ e φ, not_exists]

private lemma evalForm_imply {V ξ : Type*} (eqR memR : V → V → Prop) {n : ℕ}
    (b : Fin n → V) (e : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalForm eqR memR b e (φ 🡒 ψ) ↔ (evalForm eqR memR b e φ → evalForm eqR memR b e ψ) := by
  change evalForm eqR memR b e (∼φ) ∨ evalForm eqR memR b e ψ ↔ _
  rw [evalForm_neg]
  tauto

private lemma evalForm_iff {V ξ : Type*} (eqR memR : V → V → Prop) {n : ℕ}
    (b : Fin n → V) (e : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalForm eqR memR b e (φ 🡘 ψ) ↔ (evalForm eqR memR b e φ ↔ evalForm eqR memR b e ψ) := by
  change evalForm eqR memR b e (φ 🡒 ψ) ∧ evalForm eqR memR b e (ψ 🡒 φ) ↔ _
  rw [evalForm_imply, evalForm_imply]
  tauto

private lemma evalTerm_bShift {V ξ : Type*} {n : ℕ} (x : V) (b : Fin n → V) (e : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    evalTerm (x :> b) e (Rew.bShift t) = evalTerm b e t := by
  cases t with
  | bvar i => rfl
  | fvar y => rfl
  | func f _ => exact f.elim

private lemma evalTerm_rew {V ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (b : Fin n₂ → V) (e : ξ₂ → V) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    evalTerm b e (ω t) =
      evalTerm (fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) t := by
  cases t with
  | bvar i => rfl
  | fvar y => rfl
  | func f _ => exact f.elim

private lemma evalForm_rewAux {V ξ₁ ξ₂ : Type*} (eqR memR : V → V → Prop) :
    ∀ {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (b : Fin n₂ → V) (e : ξ₂ → V)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      evalForm eqR memR b e (Semiformula.rewAux ω φ) ↔
        evalForm eqR memR (fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) φ
  | _, _, _, _, _, .verum => Iff.rfl
  | _, _, _, _, _, .falsum => Iff.rfl
  | _, _, ω, b, e, .rel .eq v => by
    change eqR (evalTerm b e (ω (v 0))) (evalTerm b e (ω (v 1))) ↔ _
    rw [evalTerm_rew ω b e (v 0), evalTerm_rew ω b e (v 1)]
    rfl
  | _, _, ω, b, e, .rel .mem v => by
    change memR (evalTerm b e (ω (v 0))) (evalTerm b e (ω (v 1))) ↔ _
    rw [evalTerm_rew ω b e (v 0), evalTerm_rew ω b e (v 1)]
    rfl
  | _, _, ω, b, e, .nrel .eq v => by
    change ¬ eqR (evalTerm b e (ω (v 0))) (evalTerm b e (ω (v 1))) ↔ _
    rw [evalTerm_rew ω b e (v 0), evalTerm_rew ω b e (v 1)]
    rfl
  | _, _, ω, b, e, .nrel .mem v => by
    change ¬ memR (evalTerm b e (ω (v 0))) (evalTerm b e (ω (v 1))) ↔ _
    rw [evalTerm_rew ω b e (v 0), evalTerm_rew ω b e (v 1)]
    rfl
  | _, _, ω, b, e, .and φ ψ => by
    change evalForm eqR memR b e (Semiformula.rewAux ω φ) ∧
      evalForm eqR memR b e (Semiformula.rewAux ω ψ) ↔ _
    rw [evalForm_rewAux eqR memR ω b e φ, evalForm_rewAux eqR memR ω b e ψ]
    rfl
  | _, _, ω, b, e, .or φ ψ => by
    change evalForm eqR memR b e (Semiformula.rewAux ω φ) ∨
      evalForm eqR memR b e (Semiformula.rewAux ω ψ) ↔ _
    rw [evalForm_rewAux eqR memR ω b e φ, evalForm_rewAux eqR memR ω b e ψ]
    rfl
  | _, _, ω, b, e, .all φ => by
    change (∀ x : V, evalForm eqR memR (x :> b) e (Semiformula.rewAux ω.q φ)) ↔
      (∀ x : V, evalForm eqR memR (x :> fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) φ)
    apply forall_congr'
    intro x
    rw [evalForm_rewAux eqR memR ω.q (x :> b) e φ]
    have hb : (fun i => evalTerm (x :> b) e (ω.q #i)) = (x :> fun i => evalTerm b e (ω #i)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact evalTerm_bShift x b e (ω #i)
    have he : (fun y => evalTerm (x :> b) e (ω.q &y)) = (fun y => evalTerm b e (ω &y)) := by
      funext y
      exact evalTerm_bShift x b e (ω &y)
    rw [hb, he]
  | _, _, ω, b, e, .exs φ => by
    change (∃ x : V, evalForm eqR memR (x :> b) e (Semiformula.rewAux ω.q φ)) ↔
      (∃ x : V, evalForm eqR memR (x :> fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) φ)
    apply exists_congr
    intro x
    rw [evalForm_rewAux eqR memR ω.q (x :> b) e φ]
    have hb : (fun i => evalTerm (x :> b) e (ω.q #i)) = (x :> fun i => evalTerm b e (ω #i)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact evalTerm_bShift x b e (ω #i)
    have he : (fun y => evalTerm (x :> b) e (ω.q &y)) = (fun y => evalTerm b e (ω &y)) := by
      funext y
      exact evalTerm_bShift x b e (ω &y)
    rw [hb, he]

private lemma evalForm_rew {V ξ₁ ξ₂ : Type*} (eqR memR : V → V → Prop) {n₁ n₂ : ℕ}
    (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (b : Fin n₂ → V) (e : ξ₂ → V) (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    evalForm eqR memR b e (ω ▹ φ) ↔
      evalForm eqR memR (fun i => evalTerm b e (ω #i)) (fun y => evalTerm b e (ω &y)) φ :=
  evalForm_rewAux eqR memR ω b e φ

private lemma evalForm_subst {V ξ : Type*} (eqR memR : V → V → Prop) {n₁ n₂ : ℕ}
    (b : Fin n₂ → V) (e : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n₁)
    (w : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂) :
    evalForm eqR memR b e (φ ⇜ w) ↔
      evalForm eqR memR (fun i => evalTerm b e (w i)) e φ :=
  evalForm_rew eqR memR (Rew.subst w) b e φ

private lemma evalForm_emb {V ξ : Type*} (eqR memR : V → V → Prop) {n : ℕ}
    (b : Fin n → V) (e : ξ → V) (φ : Semisentence ℒₛₑₜ n) :
    evalForm eqR memR b e (Rewriting.emb φ) ↔
      evalForm eqR memR b Empty.elim φ := by
  rw [evalForm_rew]
  have he : (fun y : Empty => evalTerm b e ((Rew.emb : Rew ℒₛₑₜ Empty n ξ n) &y)) = Empty.elim := by
    funext y; exact y.elim
  rw [he]
  rfl

private lemma fv_freeVariables_lt_fvSup {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

private def ModelsSentence (M : Type) (mem : M → M → Prop) (σ : SetTheorySentence) : Prop :=
  evalForm Eq mem Fin.elim0 Empty.elim σ

private def ModelsZFC (M : Type) (mem : M → M → Prop) : Prop :=
  ∀ σ ∈ 𝗭𝗙𝗖, ModelsSentence M mem σ

section

open C14Cert
section
variable {V ξ : Type} {m : V → V → Prop}
lemma termBridge {n} (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose e ε t = evalTerm e ε t := by
  cases t with
  | bvar i => exact tv_bvar e ε i
  | fvar x => exact tv_fvar e ε x
  | func f _ => exact f.elim

lemma semantics (m : V → V → Prop) {n} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose m e ε φ ↔ evalForm Eq m e ε φ := by
  induction φ with
  | verum => exact ev_verum m e ε
  | falsum => exact ev_falsum m e ε
  | rel r v => cases r <;> simp only [ev_rel_eq,ev_rel_mem,termBridge,evalForm]
  | nrel r v => cases r <;> simp only [ev_nrel_eq,ev_nrel_mem,termBridge,evalForm]
  | and _ _ i j => exact (ev_and m e ε _ _).trans (and_congr (i e) (j e))
  | or _ _ i j => exact (ev_or m e ε _ _).trans (or_congr (i e) (j e))
  | all _ i => exact (ev_all m e ε _).trans (forall_congr' fun x => i (x :> e))
  | exs _ i => exact (ev_exs m e ε _).trans (exists_congr fun x => i (x :> e))

end
end
private theorem zfc_complete (σ : SetTheorySentence)
    (hsem : ∀ (M : Type) (mem : M → M → Prop), ModelsZFC M mem → ModelsSentence M mem σ) :
    Entailment.Provable 𝗭𝗙𝗖 σ := by
  apply C14Cert.complete
  intro V m h
  exact (semantics m _ _ σ).mpr (hsem V m fun ψ hψ => (semantics m _ _ ψ).mp (h ψ hψ))

-- ## Layer 3: Formula-as-function semantics & ZFC model toolkit

private lemma evalForm_conj {M ξ : Type*} (mem : M → M → Prop) {m : ℕ}
    (b : Fin m → M) (e : ξ → M) :
    ∀ {n : ℕ} (v : Fin n → Semiformula ℒₛₑₜ ξ m),
      evalForm Eq mem b e (Matrix.conj v) ↔ ∀ i : Fin n, evalForm Eq mem b e (v i)
  | 0, _ => by
    simp only [Matrix.conj, evalForm, true_iff]
    intro i; exact i.elim0
  | n + 1, v => by
    change evalForm Eq mem b e (v 0) ∧ evalForm Eq mem b e (Matrix.conj (Matrix.vecTail v)) ↔ _
    rw [evalForm_conj mem b e (Matrix.vecTail v)]
    constructor
    · rintro ⟨h0, ht⟩ i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact ht j
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩

private def vecAppend {M : Type*} {m k : ℕ} (v : Fin k → M) (b : Fin m → M) : Fin (m + k) → M :=
  fun p => if h : p.val < k then v ⟨p.val, h⟩ else b ⟨p.val - k, by omega⟩

private lemma vecAppend_addCast {M : Type*} {m k : ℕ} (v : Fin k → M) (b : Fin m → M) (i : Fin k) :
    vecAppend v b (i.addCast m) = v i := by
  simp only [vecAppend, Fin.addCast, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]

private lemma vecAppend_addNat {M : Type*} {m k : ℕ} (v : Fin k → M) (b : Fin m → M) (j : Fin m) :
    vecAppend v b (j.addNat k) = b j := by
  have hlt : ¬ (j.val + k < k) := by omega
  simp only [vecAppend, Fin.val_addNat, hlt, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

private lemma vecCons_vecAppend {M : Type*} {m k : ℕ} (x : M) (w : Fin k → M) (b : Fin m → M) :
    (x :> vecAppend w b) = vecAppend (x :> w) b := by
  funext p
  cases p using Fin.cases with
  | zero => simp [vecAppend]
  | succ q =>
    simp only [Matrix.cons_val_succ, vecAppend, Fin.val_succ]
    by_cases hq : q.val < k
    · have hq' : q.val + 1 < k + 1 := by omega
      simp only [hq, hq', ↓reduceDIte]
      rfl
    · have hq' : ¬ (q.val + 1 < k + 1) := by omega
      simp only [hq, hq', ↓reduceDIte]
      have hsub : q.val - k = q.val + 1 - (k + 1) := by omega
      congr 1; exact Fin.ext hsub

private lemma evalForm_allItr {M ξ : Type*} (mem : M → M → Prop) {m : ℕ}
    (b : Fin m → M) (e : ξ → M) :
    ∀ {k : ℕ} (σ : Semiformula ℒₛₑₜ ξ (m + k)),
      evalForm Eq mem b e (∀¹^[k] σ) ↔ ∀ v : Fin k → M, evalForm Eq mem (vecAppend v b) e σ
  | 0, σ => by
    change evalForm Eq mem b e σ ↔ ∀ v : Fin 0 → M, evalForm Eq mem (vecAppend v b) e σ
    have h0 : ∀ v : Fin 0 → M, vecAppend v b = b := fun v => by
      funext p; simp [vecAppend]
    constructor
    · intro h v; rw [h0]; exact h
    · intro h; rw [← h0 Fin.elim0]; exact h Fin.elim0
  | k + 1, σ => by
    change evalForm Eq mem b e (∀¹^[k] (∀¹ σ)) ↔ _
    rw [evalForm_allItr mem b e (∀¹ σ)]
    constructor
    · intro h v
      have h1 := h (fun i => v i.succ) (v 0)
      rw [vecCons_vecAppend] at h1
      have hv : (v 0 :> fun i => v i.succ) = v := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [hv] at h1
    · intro h w x
      rw [vecCons_vecAppend]
      exact h (x :> w)

private lemma evalForm_nestFormulae {M ξ : Type*} (mem : M → M → Prop) {n m : ℕ}
    (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ n) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1)) :
    evalForm Eq mem b e (φ.nestFormulae Ψ) ↔
      ∀ v : Fin n → M, (∀ i, evalForm Eq mem (v i :> b) e (Ψ i)) → evalForm Eq mem v e φ := by
  unfold Semiformula.nestFormulae
  rw [evalForm_allItr]
  apply forall_congr'
  intro v
  rw [evalForm_imply, evalForm_conj, evalForm_subst]
  have hφ : (fun i => evalTerm (vecAppend v b) e #(i.addCast m)) = v := by
    funext i; exact vecAppend_addCast v b i
  rw [hφ]
  refine imp_congr ?_ Iff.rfl
  apply forall_congr'
  intro i
  rw [evalForm_subst]
  have hψ : (fun k => evalTerm (vecAppend v b) e ((#(i.addCast m) :> fun j => #(j.addNat n)) k)) =
      (v i :> b) := by
    funext k
    cases k using Fin.cases with
    | zero => exact vecAppend_addCast v b i
    | succ j => exact vecAppend_addNat v b j
  rw [hψ]

private lemma evalForm_nestFormulae_unique {M ξ : Type*} (mem : M → M → Prop) {n m : ℕ}
    (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ n) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1))
    (a : Fin n → M) (ha : ∀ i x, evalForm Eq mem (x :> b) e (Ψ i) ↔ x = a i) :
    evalForm Eq mem b e (φ.nestFormulae Ψ) ↔ evalForm Eq mem a e φ := by
  rw [evalForm_nestFormulae]
  constructor
  · intro h
    exact h a (fun i => (ha i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext fun i => (ha i (v i)).mp (hv i)
    rwa [hva]

private lemma evalForm_nestFormulaeFunc {M ξ : Type*} (mem : M → M → Prop) {n m : ℕ}
    (z : M) (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1)) :
    evalForm Eq mem (z :> b) e (φ.nestFormulaeFunc Ψ) ↔
      ∀ v : Fin n → M, (∀ i, evalForm Eq mem (v i :> b) e (Ψ i)) →
        evalForm Eq mem (z :> v) e φ := by
  unfold Semiformula.nestFormulaeFunc
  rw [evalForm_allItr]
  apply forall_congr'
  intro v
  rw [evalForm_imply, evalForm_conj, evalForm_subst]
  have hφ : (fun k => evalTerm (vecAppend v (z :> b)) e
      ((#((0 : Fin (m + 1)).addNat n) :> fun i => #(i.addCast m.succ)) k)) = (z :> v) := by
    funext k
    cases k using Fin.cases with
    | zero => exact vecAppend_addNat v (z :> b) 0
    | succ i => exact vecAppend_addCast v (z :> b) i
  rw [hφ]
  refine imp_congr ?_ Iff.rfl
  apply forall_congr'
  intro i
  rw [evalForm_subst]
  have hψ : (fun k => evalTerm (vecAppend v (z :> b)) e
      ((#(i.addCast m.succ) :> fun j => #(j.succ.addNat n)) k)) = (v i :> b) := by
    funext k
    cases k using Fin.cases with
    | zero => exact vecAppend_addCast v (z :> b) i
    | succ j => exact vecAppend_addNat v (z :> b) j.succ
  rw [hψ]

private lemma evalForm_nestFormulaeFunc_unique {M ξ : Type*} (mem : M → M → Prop) {n m : ℕ}
    (z : M) (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1))
    (a : Fin n → M) (ha : ∀ i x, evalForm Eq mem (x :> b) e (Ψ i) ↔ x = a i) :
    evalForm Eq mem (z :> b) e (φ.nestFormulaeFunc Ψ) ↔ evalForm Eq mem (z :> a) e φ := by
  rw [evalForm_nestFormulaeFunc]
  constructor
  · intro h
    exact h a (fun i => (ha i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext fun i => (ha i (v i)).mp (hv i)
    rwa [hva]

private lemma evalForm_allClosure {M ξ : Type*} (mem : M → M → Prop) (e : ξ → M) :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k),
      evalForm Eq mem Fin.elim0 e (∀¹* φ) ↔ ∀ v : Fin k → M, evalForm Eq mem v e φ
  | 0, φ => by
    change evalForm Eq mem Fin.elim0 e φ ↔ ∀ v : Fin 0 → M, evalForm Eq mem v e φ
    constructor
    · intro h v; have hv : v = Fin.elim0 := funext fun i => i.elim0; rw [hv]; exact h
    · intro h; exact h Fin.elim0
  | k + 1, φ => by
    change evalForm Eq mem Fin.elim0 e (∀¹* (∀¹ φ)) ↔ _
    rw [evalForm_allClosure mem e (∀¹ φ)]
    constructor
    · intro h v
      have h1 := h (fun i => v i.succ) (v 0)
      have hv : (v 0 :> fun i => v i.succ) = v := funext fun i => by
        cases i using Fin.cases <;> rfl
      rwa [hv] at h1
    · intro h w x; exact h (x :> w)

private lemma evalForm_congr_fv {M ξ : Type*} [DecidableEq ξ] (mem : M → M → Prop) :
    ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) (b : Fin n → M) {e₁ e₂ : ξ → M},
      (∀ x ∈ φ.freeVariables, e₁ x = e₂ x) →
      (evalForm Eq mem b e₁ φ ↔ evalForm Eq mem b e₂ φ)
  | _, .verum, _, _, _, _ => Iff.rfl
  | _, .falsum, _, _, _, _ => Iff.rfl
  | _, .rel r v, b, e₁, e₂, he => by
    have ht : ∀ i, evalTerm b e₁ (v i) = evalTerm b e₂ (v i) := by
      intro i
      cases hvi : v i with
      | bvar _ => rfl
      | fvar x =>
        apply he x
        simp only [Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, by simp [hvi, Semiterm.freeVariables]⟩
      | func f _ => exact f.elim
    cases r <;> simp only [evalForm, ht]
  | _, .nrel r v, b, e₁, e₂, he => by
    have ht : ∀ i, evalTerm b e₁ (v i) = evalTerm b e₂ (v i) := by
      intro i
      cases hvi : v i with
      | bvar _ => rfl
      | fvar x =>
        apply he x
        simp only [Semiformula.freeVariables, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, by simp [hvi, Semiterm.freeVariables]⟩
      | func f _ => exact f.elim
    cases r <;> simp only [evalForm, ht]
  | _, .and φ ψ, b, _, _, he => by
    simp only [evalForm]
    exact and_congr
      (evalForm_congr_fv mem φ b (fun x hx => he x (Finset.mem_union_left _ hx)))
      (evalForm_congr_fv mem ψ b (fun x hx => he x (Finset.mem_union_right _ hx)))
  | _, .or φ ψ, b, _, _, he => by
    simp only [evalForm]
    exact or_congr
      (evalForm_congr_fv mem φ b (fun x hx => he x (Finset.mem_union_left _ hx)))
      (evalForm_congr_fv mem ψ b (fun x hx => he x (Finset.mem_union_right _ hx)))
  | _, .all φ, b, _, _, he => by
    simp only [evalForm]
    exact forall_congr' fun x => evalForm_congr_fv mem φ (x :> b) he
  | _, .exs φ, b, _, _, he => by
    simp only [evalForm]
    exact exists_congr fun x => evalForm_congr_fv mem φ (x :> b) he

private lemma evalTerm_toEmpty {M : Type*} {n : ℕ} (b : Fin n → M) (e : ℕ → M) :
    ∀ (t : Semiterm ℒₛₑₜ ℕ n) (h : t.freeVariables = ∅),
      evalTerm b Empty.elim (t.toEmpty h) = evalTerm b e t
  | .bvar _, _ => rfl
  | .fvar x, h => (Finset.notMem_empty x (h ▸ Finset.mem_singleton_self x)).elim
  | .func f _, _ => f.elim

private lemma evalForm_toEmpty {M : Type*} (mem : M → M → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (h : φ.freeVariables = ∅) (b : Fin n → M) (e : ℕ → M),
      evalForm Eq mem b Empty.elim (φ.toEmpty h) ↔ evalForm Eq mem b e φ
  | _, .verum, _, _, _ => Iff.rfl
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .rel r v, h, b, e => by
    cases r with
    | eq =>
      simp only [Semiformula.toEmpty, evalForm]
      rw [evalTerm_toEmpty b e (v 0), evalTerm_toEmpty b e (v 1)]
    | mem =>
      simp only [Semiformula.toEmpty, evalForm]
      rw [evalTerm_toEmpty b e (v 0), evalTerm_toEmpty b e (v 1)]
  | _, .nrel r v, h, b, e => by
    cases r with
    | eq =>
      simp only [Semiformula.toEmpty, evalForm]
      rw [evalTerm_toEmpty b e (v 0), evalTerm_toEmpty b e (v 1)]
    | mem =>
      simp only [Semiformula.toEmpty, evalForm]
      rw [evalTerm_toEmpty b e (v 0), evalTerm_toEmpty b e (v 1)]
  | _, .and φ ψ, h, b, e => by
    simp only [Semiformula.toEmpty, evalForm]
    exact and_congr (evalForm_toEmpty mem φ _ b e) (evalForm_toEmpty mem ψ _ b e)
  | _, .or φ ψ, h, b, e => by
    simp only [Semiformula.toEmpty, evalForm]
    exact or_congr (evalForm_toEmpty mem φ _ b e) (evalForm_toEmpty mem ψ _ b e)
  | _, .all φ, h, b, e => by
    simp only [Semiformula.toEmpty, evalForm]
    exact forall_congr' fun x => evalForm_toEmpty mem φ h (x :> b) e
  | _, .exs φ, h, b, e => by
    simp only [Semiformula.toEmpty, evalForm]
    exact exists_congr fun x => evalForm_toEmpty mem φ h (x :> b) e

private lemma fixitr_fvar_zero (m x : ℕ) :
    (Rew.fixitr (L := ℒₛₑₜ) 0 m) (&x : Semiterm ℒₛₑₜ ℕ 0) =
      if h : x < m then #(Fin.natAdd 0 ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr 0 m &x) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']
      rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]
        rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]
        rfl

private lemma evalForm_of_univCl {M : Type*} (mem : M → M → Prop) (φ : Proposition ℒₛₑₜ)
    (h : evalForm Eq mem Fin.elim0 Empty.elim φ.univCl) (e : ℕ → M) :
    evalForm Eq mem Fin.elim0 e φ := by
  unfold Semiformula.univCl at h
  rw [evalForm_toEmpty mem φ.univCl' _ Fin.elim0 e] at h
  unfold Semiformula.univCl' at h
  rw [evalForm_allClosure] at h
  have hv := h (fun i : Fin (0 + φ.fvSup) => e i.val)
  rw [evalForm_rew] at hv
  have hb : (fun i : Fin 0 => evalTerm (fun j : Fin (0 + φ.fvSup) => e j.val) e (Rew.fixitr 0 φ.fvSup #i)) =
      Fin.elim0 := funext fun i => i.elim0
  rw [hb] at hv
  refine (evalForm_congr_fv mem φ Fin.elim0 ?_).mp hv
  intro x hx
  have hlt : x < φ.fvSup := fv_freeVariables_lt_fvSup φ hx
  rw [fixitr_fvar_zero, dif_pos hlt]
  simp [evalTerm]

-- Operator & bounded-quantifier & faf evaluation helpers.
private lemma evalForm_op_eq {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t u : Semiterm ℒₛₑₜ ξ n) :
    evalForm Eq mem b e (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      evalTerm b e t = evalTerm b e u := by
  unfold Semiformula.Operator.operator
  rw [evalForm_subst, evalForm_emb]
  rfl

private lemma evalForm_op_mem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t u : Semiterm ℒₛₑₜ ξ n) :
    evalForm Eq mem b e (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (evalTerm b e t) (evalTerm b e u) := by
  unfold Semiformula.Operator.operator
  rw [evalForm_subst, evalForm_emb]
  rfl

private lemma evalForm_ballMem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalForm Eq mem b e (Semiformula.ballMem t φ) ↔
      ∀ x : M, mem x (evalTerm b e t) → evalForm Eq mem (x :> b) e φ := by
  unfold Semiformula.ballMem
  change (∀ x : M, evalForm Eq mem (x :> b) e (_ 🡒 φ)) ↔ _
  apply forall_congr'; intro x
  rw [evalForm_imply, evalForm_op_mem, evalTerm_bShift]
  rfl

private lemma evalForm_bexsMem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalForm Eq mem b e (Semiformula.bexsMem t φ) ↔
      ∃ x : M, mem x (evalTerm b e t) ∧ evalForm Eq mem (x :> b) e φ := by
  unfold Semiformula.bexsMem
  change (∃ x : M, evalForm Eq mem (x :> b) e _ ∧ evalForm Eq mem (x :> b) e φ) ↔ _
  apply exists_congr; intro x
  rw [evalForm_op_mem, evalTerm_bShift]
  rfl

private lemma evalForm_existsUnique {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalForm Eq mem b e (∃¹! φ) ↔ ∃! x : M, evalForm Eq mem (x :> b) e φ := by
  unfold Semiformula.existsUnique
  change (∃ y : M, evalForm Eq mem (y :> b) e (φ ⇜ _) ∧
    ∀ z : M, evalForm Eq mem (z :> y :> b) e ((φ ⇜ _) 🡒 _)) ↔ _
  apply exists_congr; intro y
  rw [evalForm_subst]
  have hy : (fun i : Fin (n + 1) => evalTerm (y :> b) e ((#0 :> fun x => #(BinderNotation.finSuccItr x 1)) i)) =
      (y :> b) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [hy]
  apply and_congr_right; intro _
  apply forall_congr'; intro z
  rw [evalForm_imply, evalForm_subst, evalForm_op_eq]
  have hz : (fun i : Fin (n + 1) => evalTerm (z :> y :> b) e ((#0 :> fun x => #(BinderNotation.finSuccItr x 2)) i)) =
      (z :> b) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [hz]; rfl

private lemma evalForm_faf_eq {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 = #0”))) ↔ a₁ = a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 = #0”))) ↔ _
  simp only [evalForm_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 = #0”)) ↔ _
  simp only [evalForm_imply, h₂, forall_eq, evalForm_op_eq]
  rfl

private lemma evalForm_faf_ne {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ≠ #0”))) ↔ a₁ ≠ a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ≠ #0”))) ↔ _
  simp only [evalForm_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 ≠ #0”)) ↔ _
  simp only [evalForm_imply, h₂, forall_eq, evalForm_neg, evalForm_op_eq]
  rfl

private lemma evalForm_faf_mem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∈ #0”))) ↔ mem a₁ a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∈ #0”))) ↔ _
  simp only [evalForm_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 ∈ #0”)) ↔ _
  simp only [evalForm_imply, h₂, forall_eq, evalForm_op_mem]
  rfl

private lemma evalForm_faf_not_mem {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∉ #0”))) ↔ ¬ mem a₁ a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∉ #0”))) ↔ _
  simp only [evalForm_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 ∉ #0”)) ↔ _
  simp only [evalForm_imply, h₂, forall_eq, evalForm_neg, evalForm_op_mem]
  rfl

private lemma evalForm_faf_ball {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ : Semiformula ℒₛₑₜ ξ (n + 1)) (φ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a : M) (ha : ∀ x, evalForm Eq mem (x :> b) e Ψ ↔ x = a) :
    evalForm Eq mem b e (∀¹ (Ψ 🡒 Semiformula.ballMem #0 φ)) ↔
      ∀ x : M, mem x a → evalForm Eq mem (x :> a :> b) e φ := by
  change (∀ v, evalForm Eq mem (v :> b) e (Ψ 🡒 Semiformula.ballMem #0 φ)) ↔ _
  simp only [evalForm_imply, ha, forall_eq, evalForm_ballMem]
  rfl

private lemma evalForm_faf_bexs {M ξ : Type*} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ : Semiformula ℒₛₑₜ ξ (n + 1)) (φ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a : M) (ha : ∀ x, evalForm Eq mem (x :> b) e Ψ ↔ x = a) :
    evalForm Eq mem b e (∀¹ (Ψ 🡒 Semiformula.bexsMem #0 φ)) ↔
      ∃ x : M, mem x a ∧ evalForm Eq mem (x :> a :> b) e φ := by
  change (∀ v, evalForm Eq mem (v :> b) e (Ψ 🡒 Semiformula.bexsMem #0 φ)) ↔ _
  simp only [evalForm_imply, ha, forall_eq, evalForm_bexsMem]
  rfl

-- Unpacking ZFC axioms in an arbitrary normal model `(M, mem) ⊧ 𝗭𝗙𝗖`.
section ZFCModel

variable {M : Type} {mem : M → M → Prop}

private lemma zfc_ext (hZFC : ModelsZFC M mem) {x y : M}
    (h : ∀ z, mem z x ↔ mem z y) : x = y := by
  have hax := hZFC Axiom.extentionality (Or.inl ZermeloFraenkel.axiom_of_extentionality)
  have hxy := hax x y
  rw [evalForm_iff] at hxy
  exact hxy.mpr fun z => (evalForm_iff Eq mem _ _ _ _).mpr (h z)

private lemma zfc_empty (hZFC : ModelsZFC M mem) : ∃ e : M, ∀ y, ¬ mem y e := by
  have hax := hZFC Axiom.empty (Or.inl ZermeloFraenkel.axiom_of_empty_set)
  exact hax

private lemma zfc_pairing (hZFC : ModelsZFC M mem) (x y : M) :
    ∃ z : M, ∀ w, mem w z ↔ w = x ∨ w = y := by
  have hax := hZFC Axiom.pairing (Or.inl ZermeloFraenkel.axiom_of_pairing)
  obtain ⟨z, hz⟩ := hax x y
  refine ⟨z, fun w => ?_⟩
  have hw := hz w
  rw [evalForm_iff] at hw
  exact hw

private lemma zfc_union (hZFC : ModelsZFC M mem) (x : M) :
    ∃ y : M, ∀ z, mem z y ↔ ∃ w, mem w x ∧ mem z w := by
  have hax := hZFC Axiom.union (Or.inl ZermeloFraenkel.axiom_of_union)
  obtain ⟨y, hy⟩ := hax x
  refine ⟨y, fun z => ?_⟩
  have hz := hy z
  rw [evalForm_iff, evalForm_op_mem, evalForm_bexsMem] at hz
  exact hz

private lemma zfc_power (hZFC : ModelsZFC M mem) (x : M) :
    ∃ y : M, ∀ z, mem z y ↔ ∀ w, mem w z → mem w x := by
  have hax := hZFC Axiom.power (Or.inl ZermeloFraenkel.axiom_of_power_set)
  obtain ⟨y, hy⟩ := hax x
  refine ⟨y, fun z => ?_⟩
  have hz := hy z
  rw [evalForm_iff, evalForm_op_mem, evalForm_subst] at hz
  unfold isSubsetOf at hz
  rw [evalForm_ballMem] at hz
  refine hz.trans ?_
  apply forall_congr'; intro w
  exact imp_congr Iff.rfl (evalForm_op_mem mem _ _ _ _)

private lemma zfc_foundation (hZFC : ModelsZFC M mem) {x a : M} (ha : mem a x) :
    ∃ y : M, mem y x ∧ ∀ z, mem z x → ¬ mem z y := by
  have hax := hZFC Axiom.foundation (Or.inl ZermeloFraenkel.axiom_of_foundation)
  have hx := hax x
  rw [evalForm_imply, evalForm_bexsMem] at hx
  have hne : evalForm Eq mem ![x] Empty.elim (isNonempty ⇜ ![#0]) := by
    rw [evalForm_subst]
    exact ⟨a, ha⟩
  obtain ⟨y, hyx, hy⟩ := hx hne
  rw [evalForm_ballMem] at hy
  exact ⟨y, hyx, hy⟩

private lemma zfc_sep (hZFC : ModelsZFC M mem) (φ : SetTheorySemiproposition 1)
    (e : ℕ → M) (x : M) :
    ∃ y : M, ∀ z, mem z y ↔ mem z x ∧ evalForm Eq mem ![z] e φ := by
  have hax := hZFC (Axiom.separationSchema φ) (Or.inl (ZermeloFraenkel.axiom_of_separation φ))
  have hev := evalForm_of_univCl mem _ hax e
  obtain ⟨y, hy⟩ := hev x
  refine ⟨y, fun z => ?_⟩
  have hz := hy z
  rw [evalForm_iff] at hz
  refine hz.trans (and_congr_right fun _ => ?_)
  rw [evalForm_subst]
  have hb : (fun i : Fin 1 => evalTerm (z :> y :> x :> Fin.elim0) e ((#0 :> ![]) i)) = ![z] := by
    funext i; fin_cases i; rfl
  rw [hb]

private lemma zfc_infinity (hZFC : ModelsZFC M mem) :
    ∃ I : M, (∀ e, (∀ y, ¬ mem y e) → mem e I) ∧
      (∀ x, mem x I → ∀ x', (∀ z, mem z x' ↔ z = x ∨ mem z x) → mem x' I) := by
  have hax := hZFC Axiom.infinity (Or.inl ZermeloFraenkel.axiom_of_infinity)
  obtain ⟨I, h0, hs⟩ := hax
  refine ⟨I, ?_, ?_⟩
  · intro e he
    have h1 := h0 e
    rw [evalForm_imply, evalForm_subst] at h1
    exact h1 he
  · rw [evalForm_ballMem] at hs
    intro x hx x' hx'
    have h2 := hs x hx x'
    rw [evalForm_imply, evalForm_subst] at h2
    apply h2
    intro z
    rw [evalForm_iff]
    exact hx' z

-- Canonical set constructors inside `(M, mem) ⊧ 𝗭𝗙𝗖`
private noncomputable def emptySet (hZFC : ModelsZFC M mem) : M :=
  (zfc_empty hZFC).choose

private lemma not_mem_emptySet (hZFC : ModelsZFC M mem) (y : M) : ¬ mem y (emptySet hZFC) :=
  (zfc_empty hZFC).choose_spec y

private lemma eq_emptySet_iff (hZFC : ModelsZFC M mem) (e : M) :
    (∀ y, ¬ mem y e) ↔ e = emptySet hZFC := by
  constructor
  · intro h; exact zfc_ext hZFC fun z => ⟨fun hz => (h z hz).elim, fun hz => (not_mem_emptySet hZFC z hz).elim⟩
  · rintro rfl; exact not_mem_emptySet hZFC

private noncomputable def doubletonSet (hZFC : ModelsZFC M mem) (x y : M) : M :=
  (zfc_pairing hZFC x y).choose

private lemma mem_doubletonSet (hZFC : ModelsZFC M mem) (x y z : M) :
    mem z (doubletonSet hZFC x y) ↔ z = x ∨ z = y :=
  (zfc_pairing hZFC x y).choose_spec z

private lemma eval_doubleton_dfn (hZFC : ModelsZFC M mem) (p x y : M) :
    evalForm Eq mem ![p, x, y] Empty.elim doubleton.dfn ↔ p = doubletonSet hZFC x y := by
  unfold doubleton.dfn
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff] at hz
    exact hz.trans (mem_doubletonSet hZFC x y z).symm
  · rintro rfl z
    rw [evalForm_iff]
    exact mem_doubletonSet hZFC x y z

private noncomputable def singletonSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  doubletonSet hZFC x x

private lemma mem_singletonSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (singletonSet hZFC x) ↔ z = x := by
  simp [singletonSet, mem_doubletonSet]

private lemma eval_singleton_dfn (hZFC : ModelsZFC M mem) (p x : M) :
    evalForm Eq mem ![p, x] Empty.elim singleton.dfn ↔ p = singletonSet hZFC x := by
  unfold singleton.dfn
  rw [evalForm_subst]
  have hb : (fun i : Fin 3 => evalTerm ![p, x] Empty.elim ((#0 :> #1 :> #1 :> ![]) i)) = ![p, x, x] := by
    funext i; fin_cases i <;> rfl
  rw [hb]
  exact eval_doubleton_dfn hZFC p x x

private noncomputable def sUnionSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  (zfc_union hZFC x).choose

private lemma mem_sUnionSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (sUnionSet hZFC x) ↔ ∃ w, mem w x ∧ mem z w :=
  (zfc_union hZFC x).choose_spec z

private lemma eval_sUnion_dfn (hZFC : ModelsZFC M mem) (u x : M) :
    evalForm Eq mem ![u, x] Empty.elim sUnion.dfn ↔ u = sUnionSet hZFC x := by
  unfold sUnion.dfn
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff, evalForm_op_mem, evalForm_bexsMem] at hz
    exact hz.trans (mem_sUnionSet hZFC x z).symm
  · rintro rfl z
    rw [evalForm_iff, evalForm_op_mem, evalForm_bexsMem]
    exact mem_sUnionSet hZFC x z

private noncomputable def unionSet (hZFC : ModelsZFC M mem) (x y : M) : M :=
  sUnionSet hZFC (doubletonSet hZFC x y)

private lemma mem_unionSet (hZFC : ModelsZFC M mem) (x y z : M) :
    mem z (unionSet hZFC x y) ↔ mem z x ∨ mem z y := by
  simp only [unionSet, mem_sUnionSet, mem_doubletonSet]
  constructor
  · rintro ⟨w, rfl | rfl, hzw⟩ <;> [exact Or.inl hzw; exact Or.inr hzw]
  · rintro (h | h)
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨y, Or.inr rfl, h⟩

private lemma eval_union_dfn (hZFC : ModelsZFC M mem) (u x y : M) :
    evalForm Eq mem ![u, x, y] Empty.elim union.dfn ↔ u = unionSet hZFC x y := by
  unfold union.dfn
  change (∀ d, evalForm Eq mem (d :> ![u, x, y]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ d, evalForm Eq mem (fun i => evalTerm (d :> ![u, x, y]) Empty.elim ((#0 :> #2 :> #3 :> ![]) i))
      Empty.elim doubleton.dfn ↔ d = doubletonSet hZFC x y := fun d => by
    have hb : (fun i : Fin 3 => evalTerm (d :> ![u, x, y]) Empty.elim ((#0 :> #2 :> #3 :> ![]) i)) =
        ![d, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_doubleton_dfn hZFC d x y
  have h2 : ∀ d, evalForm Eq mem (fun i => evalTerm (d :> ![u, x, y]) Empty.elim ((#1 :> #0 :> ![]) i))
      Empty.elim sUnion.dfn ↔ u = sUnionSet hZFC d := fun d => by
    have hb : (fun i : Fin 2 => evalTerm (d :> ![u, x, y]) Empty.elim ((#1 :> #0 :> ![]) i)) =
        ![u, d] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_sUnion_dfn hZFC u d
  simp only [h1, h2, forall_eq]
  rfl

private noncomputable def insertSet (hZFC : ModelsZFC M mem) (x y : M) : M :=
  unionSet hZFC (singletonSet hZFC x) y

private lemma mem_insertSet (hZFC : ModelsZFC M mem) (x y z : M) :
    mem z (insertSet hZFC x y) ↔ z = x ∨ mem z y := by
  simp [insertSet, mem_unionSet, mem_singletonSet]

private lemma eval_insert_dfn (hZFC : ModelsZFC M mem) (u x y : M) :
    evalForm Eq mem ![u, x, y] Empty.elim insert.dfn ↔ u = insertSet hZFC x y := by
  unfold insert.dfn
  change (∀ s, evalForm Eq mem (s :> ![u, x, y]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ s, evalForm Eq mem (fun i => evalTerm (s :> ![u, x, y]) Empty.elim ((#0 :> #2 :> ![]) i))
      Empty.elim singleton.dfn ↔ s = singletonSet hZFC x := fun s => by
    have hb : (fun i : Fin 2 => evalTerm (s :> ![u, x, y]) Empty.elim ((#0 :> #2 :> ![]) i)) =
        ![s, x] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_singleton_dfn hZFC s x
  have h2 : ∀ s, evalForm Eq mem (fun i => evalTerm (s :> ![u, x, y]) Empty.elim ((#1 :> #0 :> #3 :> ![]) i))
      Empty.elim union.dfn ↔ u = unionSet hZFC s y := fun s => by
    have hb : (fun i : Fin 3 => evalTerm (s :> ![u, x, y]) Empty.elim ((#1 :> #0 :> #3 :> ![]) i)) =
        ![u, s, y] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_union_dfn hZFC u s y
  simp only [h1, h2, forall_eq]
  rfl

private lemma exists_sInterSet (hZFC : ModelsZFC M mem) (x : M) :
    ∃ u : M, ∀ z, mem z u ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y := by
  let φ : SetTheorySemiproposition 1 := “z. ∀ y ∈ &0, z ∈ y”
  obtain ⟨u, hu⟩ := zfc_sep hZFC φ (fun _ => x) (sUnionSet hZFC x)
  refine ⟨u, fun z => (hu z).trans ?_⟩
  have hφ : evalForm Eq mem ![z] (fun _ => x) φ ↔ ∀ y, mem y x → mem z y := by
    dsimp only [φ]
    rw [evalForm_ballMem]
    apply forall_congr'; intro y
    exact imp_congr Iff.rfl (evalForm_op_mem mem _ _ _ _)
  rw [hφ, mem_sUnionSet hZFC]
  constructor
  · rintro ⟨⟨w, hwx, _⟩, hall⟩
    exact ⟨⟨w, hwx⟩, hall⟩
  · rintro ⟨⟨w, hwx⟩, hall⟩
    exact ⟨⟨w, hwx, hall w hwx⟩, hall⟩

private noncomputable def sInterSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  (exists_sInterSet hZFC x).choose

private lemma mem_sInterSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (sInterSet hZFC x) ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y :=
  (exists_sInterSet hZFC x).choose_spec z

private lemma eval_sInter_dfn (hZFC : ModelsZFC M mem) (u x : M) :
    evalForm Eq mem ![u, x] Empty.elim sInter.dfn ↔ u = sInterSet hZFC x := by
  unfold sInter.dfn
  have hbody : ∀ z, evalForm Eq mem (z :> ![u, x]) Empty.elim
      (“!isNonempty #2 ∧ ∀ y ∈ #2, #1 ∈ y”) ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y := by
    intro z
    change evalForm Eq mem (z :> ![u, x]) Empty.elim (isNonempty ⇜ ![#2]) ∧
      evalForm Eq mem (z :> ![u, x]) Empty.elim (Semiformula.ballMem #2 _) ↔ _
    rw [evalForm_subst, evalForm_ballMem]
    refine and_congr ?_ ?_
    · rfl
    · apply forall_congr'; intro y
      exact imp_congr Iff.rfl (evalForm_op_mem mem _ _ _ _)
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff, evalForm_op_mem] at hz
    have h1 : mem z u ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y := hz.trans (hbody z)
    exact h1.trans (mem_sInterSet hZFC x z).symm
  · rintro rfl z
    rw [evalForm_iff, evalForm_op_mem]
    exact (mem_sInterSet hZFC x z).trans (hbody z).symm

private noncomputable def kpairSet (hZFC : ModelsZFC M mem) (x y : M) : M :=
  doubletonSet hZFC (singletonSet hZFC x) (doubletonSet hZFC x y)

private lemma kpairSet_inj (hZFC : ModelsZFC M mem) {x₁ y₁ x₂ y₂ : M}
    (h : kpairSet hZFC x₁ y₁ = kpairSet hZFC x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 : mem (singletonSet hZFC x₁) (kpairSet hZFC x₂ y₂) :=
    h ▸ (mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)
  have hx : x₁ = x₂ := by
    rcases (mem_doubletonSet hZFC _ _ _).mp h1 with hs | hd
    · have : mem x₁ (singletonSet hZFC x₂) := hs ▸ (mem_singletonSet hZFC x₁ x₁).mpr rfl
      exact (mem_singletonSet hZFC x₂ x₁).mp this
    · have : mem x₂ (singletonSet hZFC x₁) := hd.symm ▸ (mem_doubletonSet hZFC x₂ y₂ x₂).mpr (Or.inl rfl)
      exact ((mem_singletonSet hZFC x₁ x₂).mp this).symm
  subst hx
  refine ⟨rfl, ?_⟩
  have h2 : mem (doubletonSet hZFC x₁ y₁) (kpairSet hZFC x₁ y₂) :=
    h ▸ (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl)
  rcases (mem_doubletonSet hZFC _ _ _).mp h2 with hs | hd
  · have hy1 : y₁ = x₁ := (mem_singletonSet hZFC x₁ y₁).mp
      (hs ▸ (mem_doubletonSet hZFC x₁ y₁ y₁).mpr (Or.inr rfl))
    have h3 : mem (doubletonSet hZFC x₁ y₂) (kpairSet hZFC x₁ y₁) :=
      h.symm ▸ (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl)
    rcases (mem_doubletonSet hZFC _ _ _).mp h3 with hs' | hd'
    · have hy2 : y₂ = x₁ := (mem_singletonSet hZFC x₁ y₂).mp
        (hs' ▸ (mem_doubletonSet hZFC x₁ y₂ y₂).mpr (Or.inr rfl))
      rw [hy1, hy2]
    · have hy2 : y₂ = x₁ := by
        have := (mem_doubletonSet hZFC x₁ y₁ y₂).mp (hd' ▸ (mem_doubletonSet hZFC x₁ y₂ y₂).mpr (Or.inr rfl))
        rcases this with rfl | rfl <;> [rfl; exact hy1]
      rw [hy1, hy2]
  · have hy1 : y₁ = x₁ ∨ y₁ = y₂ :=
      (mem_doubletonSet hZFC x₁ y₂ y₁).mp (hd ▸ (mem_doubletonSet hZFC x₁ y₁ y₁).mpr (Or.inr rfl))
    have hy2 : y₂ = x₁ ∨ y₂ = y₁ :=
      (mem_doubletonSet hZFC x₁ y₁ y₂).mp (hd.symm ▸ (mem_doubletonSet hZFC x₁ y₂ y₂).mpr (Or.inr rfl))
    rcases hy1 with rfl | rfl
    · rcases hy2 with rfl | rfl <;> rfl
    · rfl

private lemma eval_kpair_dfn (hZFC : ModelsZFC M mem) (k x y : M) :
    evalForm Eq mem ![k, x, y] Empty.elim kpair.dfn ↔ k = kpairSet hZFC x y := by
  unfold kpair.dfn
  change (∀ x', evalForm Eq mem (x' :> ![k, x, y]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ x', evalForm Eq mem (fun i => evalTerm (x' :> ![k, x, y]) Empty.elim ((#0 :> #2 :> ![]) i))
      Empty.elim singleton.dfn ↔ x' = singletonSet hZFC x := fun x' => by
    have hb : (fun i : Fin 2 => evalTerm (x' :> ![k, x, y]) Empty.elim ((#0 :> #2 :> ![]) i)) =
        ![x', x] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_singleton_dfn hZFC x' x
  simp only [h1, forall_eq]
  change (∀ z, evalForm Eq mem (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h2 : ∀ z, evalForm Eq mem (fun i => evalTerm (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim ((#0 :> #3 :> #4 :> ![]) i))
      Empty.elim doubleton.dfn ↔ z = doubletonSet hZFC x y := fun z => by
    have hb : (fun i : Fin 3 => evalTerm (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim ((#0 :> #3 :> #4 :> ![]) i)) =
        ![z, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_doubleton_dfn hZFC z x y
  have h3 : ∀ z, evalForm Eq mem (fun i => evalTerm (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim ((#2 :> #1 :> #0 :> ![]) i))
      Empty.elim doubleton.dfn ↔ k = doubletonSet hZFC (singletonSet hZFC x) z := fun z => by
    have hb : (fun i : Fin 3 => evalTerm (z :> singletonSet hZFC x :> ![k, x, y]) Empty.elim ((#2 :> #1 :> #0 :> ![]) i)) =
        ![k, singletonSet hZFC x, z] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_doubleton_dfn hZFC k (singletonSet hZFC x) z
  simp only [h2, h3, forall_eq]
  rfl

private noncomputable def pi1Set (hZFC : ModelsZFC M mem) (x : M) : M :=
  sUnionSet hZFC (sInterSet hZFC x)

private lemma eval_pi1_dfn (hZFC : ModelsZFC M mem) (p₁ x : M) :
    evalForm Eq mem ![p₁, x] Empty.elim kpair.π₁.dfn ↔ p₁ = pi1Set hZFC x := by
  unfold kpair.π₁.dfn
  change (∀ i, evalForm Eq mem (i :> ![p₁, x]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ i, evalForm Eq mem (fun j => evalTerm (i :> ![p₁, x]) Empty.elim ((#0 :> #2 :> ![]) j))
      Empty.elim sInter.dfn ↔ i = sInterSet hZFC x := fun i => by
    have hb : (fun j : Fin 2 => evalTerm (i :> ![p₁, x]) Empty.elim ((#0 :> #2 :> ![]) j)) =
        ![i, x] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sInter_dfn hZFC i x
  have h2 : ∀ i, evalForm Eq mem (fun j => evalTerm (i :> ![p₁, x]) Empty.elim ((#1 :> #0 :> ![]) j))
      Empty.elim sUnion.dfn ↔ p₁ = sUnionSet hZFC i := fun i => by
    have hb : (fun j : Fin 2 => evalTerm (i :> ![p₁, x]) Empty.elim ((#1 :> #0 :> ![]) j)) =
        ![p₁, i] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sUnion_dfn hZFC p₁ i
  simp only [h1, h2, forall_eq]
  rfl

private lemma pi1Set_kpair (hZFC : ModelsZFC M mem) (x y : M) :
    pi1Set hZFC (kpairSet hZFC x y) = x := by
  have hint : sInterSet hZFC (kpairSet hZFC x y) = singletonSet hZFC x := by
    apply zfc_ext hZFC
    intro z
    rw [mem_sInterSet hZFC, mem_singletonSet hZFC]
    constructor
    · rintro ⟨_, hall⟩
      exact (mem_singletonSet hZFC x z).mp (hall _ ((mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)))
    · rintro hzx
      subst hzx
      refine ⟨⟨singletonSet hZFC z, (mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)⟩, ?_⟩
      intro w hw
      rcases (mem_doubletonSet hZFC _ _ _).mp hw with rfl | rfl
      · exact (mem_singletonSet hZFC z z).mpr rfl
      · exact (mem_doubletonSet hZFC z y z).mpr (Or.inl rfl)
  apply zfc_ext hZFC
  intro z
  rw [pi1Set, hint, mem_sUnionSet hZFC]
  simp [mem_singletonSet hZFC]

private lemma exists_pi2Aux (hZFC : ModelsZFC M mem) (u i : M) :
    ∃ s : M, ∀ z, mem z s ↔ mem z u ∧ (mem z i → u = i) := by
  let φ : SetTheorySemiproposition 1 := “z. z ∈ &0 → &1 = &0”
  obtain ⟨s, hs⟩ := zfc_sep hZFC φ (fun k => if k = 0 then i else u) u
  refine ⟨s, fun z => (hs z).trans (and_congr_right fun _ => ?_)⟩
  dsimp only [φ]
  rw [evalForm_imply, evalForm_op_mem, evalForm_op_eq]
  rfl

private noncomputable def pi2Set (hZFC : ModelsZFC M mem) (x : M) : M :=
  sUnionSet hZFC (exists_pi2Aux hZFC (sUnionSet hZFC x) (sInterSet hZFC x)).choose

private lemma eval_pi2_dfn (hZFC : ModelsZFC M mem) (p₂ x : M) :
    evalForm Eq mem ![p₂, x] Empty.elim kpair.π₂.dfn ↔ p₂ = pi2Set hZFC x := by
  unfold kpair.π₂.dfn
  change (∀ u, evalForm Eq mem (u :> ![p₂, x]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h1 : ∀ u, evalForm Eq mem (fun j => evalTerm (u :> ![p₂, x]) Empty.elim ((#0 :> #2 :> ![]) j))
      Empty.elim sUnion.dfn ↔ u = sUnionSet hZFC x := fun u => by
    have hb : (fun j : Fin 2 => evalTerm (u :> ![p₂, x]) Empty.elim ((#0 :> #2 :> ![]) j)) =
        ![u, x] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sUnion_dfn hZFC u x
  simp only [h1, forall_eq]
  change (∀ i, evalForm Eq mem (i :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have h2 : ∀ i, evalForm Eq mem (fun j => evalTerm (i :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim ((#0 :> #3 :> ![]) j))
      Empty.elim sInter.dfn ↔ i = sInterSet hZFC x := fun i => by
    have hb : (fun j : Fin 2 => evalTerm (i :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim ((#0 :> #3 :> ![]) j)) =
        ![i, x] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sInter_dfn hZFC i x
  simp only [h2, forall_eq]
  change (∀ s, evalForm Eq mem (s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim _) ↔ _
  simp only [evalForm_imply, evalForm_subst]
  have hs_uniq : ∀ s, evalForm Eq mem (s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x])
      Empty.elim (“∀ z, z ∈ #1 ↔ z ∈ #3 ∧ (z ∈ #2 → #3 = #2)”) ↔
      s = (exists_pi2Aux hZFC (sUnionSet hZFC x) (sInterSet hZFC x)).choose := by
    intro s
    have hstep : ∀ z, evalForm Eq mem (z :> s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x])
        Empty.elim (“#0 ∈ #1 ↔ #0 ∈ #3 ∧ (#0 ∈ #2 → #3 = #2)”) ↔
        (mem z s ↔ mem z (sUnionSet hZFC x) ∧ (mem z (sInterSet hZFC x) → sUnionSet hZFC x = sInterSet hZFC x)) := by
      intro z
      rw [evalForm_iff, evalForm_op_mem]
      refine iff_congr Iff.rfl (and_congr (evalForm_op_mem mem _ _ _ _) ?_)
      rw [evalForm_imply, evalForm_op_mem, evalForm_op_eq]
      rfl
    change (∀ z, _) ↔ _
    simp only [hstep]
    constructor
    · intro hs
      apply zfc_ext hZFC
      intro z
      exact (hs z).trans ((exists_pi2Aux hZFC (sUnionSet hZFC x) (sInterSet hZFC x)).choose_spec z).symm
    · rintro rfl z
      exact (exists_pi2Aux hZFC (sUnionSet hZFC x) (sInterSet hZFC x)).choose_spec z
  have h3 : ∀ s, evalForm Eq mem (fun j => evalTerm (s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim ((#3 :> #0 :> ![]) j))
      Empty.elim sUnion.dfn ↔ p₂ = sUnionSet hZFC s := fun s => by
    have hb : (fun j : Fin 2 => evalTerm (s :> sInterSet hZFC x :> sUnionSet hZFC x :> ![p₂, x]) Empty.elim ((#3 :> #0 :> ![]) j)) =
        ![p₂, s] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sUnion_dfn hZFC p₂ s
  simp only [hs_uniq, h3, forall_eq]
  rfl

private lemma pi2Set_kpair (hZFC : ModelsZFC M mem) (x y : M) :
    pi2Set hZFC (kpairSet hZFC x y) = y := by
  have hun : sUnionSet hZFC (kpairSet hZFC x y) = doubletonSet hZFC x y := by
    apply zfc_ext hZFC
    intro z
    rw [mem_sUnionSet hZFC, mem_doubletonSet hZFC]
    constructor
    · rintro ⟨w, hw, hzw⟩
      rcases (mem_doubletonSet hZFC _ _ _).mp hw with rfl | rfl
      · exact Or.inl ((mem_singletonSet hZFC x z).mp hzw)
      · exact (mem_doubletonSet hZFC x y z).mp hzw
    · rintro (hzx | hzy)
      · subst hzx
        exact ⟨doubletonSet hZFC z y, (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl),
          (mem_doubletonSet hZFC z y z).mpr (Or.inl rfl)⟩
      · subst hzy
        exact ⟨doubletonSet hZFC x z, (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl),
          (mem_doubletonSet hZFC x z z).mpr (Or.inr rfl)⟩
  have hint : sInterSet hZFC (kpairSet hZFC x y) = singletonSet hZFC x := by
    apply zfc_ext hZFC
    intro z
    rw [mem_sInterSet hZFC, mem_singletonSet hZFC]
    constructor
    · rintro ⟨_, hall⟩
      exact (mem_singletonSet hZFC x z).mp (hall _ ((mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)))
    · rintro hzx
      subst hzx
      refine ⟨⟨singletonSet hZFC z, (mem_doubletonSet hZFC _ _ _).mpr (Or.inl rfl)⟩, ?_⟩
      intro w hw
      rcases (mem_doubletonSet hZFC _ _ _).mp hw with rfl | rfl
      · exact (mem_singletonSet hZFC z z).mpr rfl
      · exact (mem_doubletonSet hZFC z y z).mpr (Or.inl rfl)
  have hs : (exists_pi2Aux hZFC (sUnionSet hZFC (kpairSet hZFC x y))
      (sInterSet hZFC (kpairSet hZFC x y))).choose = singletonSet hZFC y := by
    apply zfc_ext hZFC
    intro z
    rw [(exists_pi2Aux hZFC _ _).choose_spec z, hun, hint, mem_doubletonSet hZFC, mem_singletonSet hZFC,
      mem_singletonSet hZFC]
    constructor
    · rintro ⟨hzx | hzy, himp⟩
      · subst hzx
        have hEq := himp rfl
        have hyx : mem y (singletonSet hZFC z) := hEq ▸ (mem_doubletonSet hZFC z y y).mpr (Or.inr rfl)
        exact ((mem_singletonSet hZFC z y).mp hyx).symm
      · exact hzy
    · rintro hzy
      subst hzy
      refine ⟨Or.inr rfl, fun hyx => ?_⟩
      subst hyx
      rfl
  apply zfc_ext hZFC
  intro z
  rw [pi2Set, hs, mem_sUnionSet hZFC]
  simp [mem_singletonSet hZFC]

private noncomputable def powerSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  (zfc_power hZFC x).choose

private lemma mem_powerSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (powerSet hZFC x) ↔ ∀ w, mem w z → mem w x :=
  (zfc_power hZFC x).choose_spec z

private lemma exists_prodSet (hZFC : ModelsZFC M mem) (X Y : M) :
    ∃ p : M, ∀ z, mem z p ↔ ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet hZFC x y := by
  let φ : SetTheorySemiproposition 1 :=
    “z. ∃ x ∈ &0, ∃ y ∈ &1, !(Rewriting.emb kpair.dfn) z x y”
  obtain ⟨p, hp⟩ := zfc_sep hZFC φ (fun k => if k = 0 then X else Y)
    (powerSet hZFC (powerSet hZFC (unionSet hZFC X Y)))
  refine ⟨p, fun z => (hp z).trans ?_⟩
  have hφ : evalForm Eq mem ![z] (fun k => if k = 0 then X else Y) φ ↔
      ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet hZFC x y := by
    dsimp only [φ]
    rw [evalForm_bexsMem]
    apply exists_congr; intro x
    apply and_congr_right; intro _
    rw [evalForm_bexsMem]
    apply exists_congr; intro y
    apply and_congr_right; intro _
    rw [evalForm_subst, evalForm_emb]
    have hb : (fun i : Fin 3 => evalTerm (y :> x :> ![z]) (fun k => if k = 0 then X else Y) ((#2 :> #1 :> #0 :> ![]) i)) =
        ![z, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]
    exact eval_kpair_dfn hZFC z x y
  rw [hφ]
  constructor
  · exact And.right
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨?_, x, hx, y, hy, rfl⟩
    rw [mem_powerSet hZFC]
    intro w hw
    rw [mem_powerSet hZFC]
    intro a ha
    rw [mem_unionSet hZFC]
    rcases (mem_doubletonSet hZFC _ _ _).mp hw with rfl | rfl
    · exact Or.inl (((mem_singletonSet hZFC x a).mp ha) ▸ hx)
    · rcases (mem_doubletonSet hZFC x y a).mp ha with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hy

private noncomputable def prodSet (hZFC : ModelsZFC M mem) (X Y : M) : M :=
  (exists_prodSet hZFC X Y).choose

private lemma mem_prodSet (hZFC : ModelsZFC M mem) (X Y z : M) :
    mem z (prodSet hZFC X Y) ↔ ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet hZFC x y :=
  (exists_prodSet hZFC X Y).choose_spec z

private lemma eval_prod_dfn (hZFC : ModelsZFC M mem) (p X Y : M) :
    evalForm Eq mem ![p, X, Y] Empty.elim prod.dfn ↔ p = prodSet hZFC X Y := by
  unfold prod.dfn
  have hbody : ∀ z, evalForm Eq mem (z :> ![p, X, Y]) Empty.elim
      (“∃ x ∈ #2, ∃ y ∈ #4, !kpair.dfn #2 x y”) ↔
      ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet hZFC x y := by
    intro z
    rw [evalForm_bexsMem]
    apply exists_congr; intro x; apply and_congr_right; intro _
    rw [evalForm_bexsMem]
    apply exists_congr; intro y; apply and_congr_right; intro _
    rw [evalForm_subst]
    have hb : (fun i : Fin 3 => evalTerm (y :> x :> z :> ![p, X, Y]) Empty.elim ((#2 :> #1 :> #0 :> ![]) i)) =
        ![z, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]
    exact eval_kpair_dfn hZFC z x y
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff, evalForm_op_mem] at hz
    exact (hz.trans (hbody z)).trans (mem_prodSet hZFC X Y z).symm
  · rintro rfl z
    rw [evalForm_iff, evalForm_op_mem]
    exact (mem_prodSet hZFC X Y z).trans (hbody z).symm

private noncomputable def succSet (hZFC : ModelsZFC M mem) (x : M) : M :=
  insertSet hZFC x x

private lemma mem_succSet (hZFC : ModelsZFC M mem) (x z : M) :
    mem z (succSet hZFC x) ↔ z = x ∨ mem z x :=
  mem_insertSet hZFC x x z

private lemma eval_succ_dfn (hZFC : ModelsZFC M mem) (y x : M) :
    evalForm Eq mem ![y, x] Empty.elim succ.dfn ↔ y = succSet hZFC x := by
  unfold succ.dfn isSucc
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    have hz := h z
    rw [evalForm_iff] at hz
    exact hz.trans (mem_succSet hZFC x z).symm
  · rintro rfl z
    rw [evalForm_iff]
    exact mem_succSet hZFC x z

private def IsInductiveModel (hZFC : ModelsZFC M mem) (I : M) : Prop :=
  mem (emptySet hZFC) I ∧ ∀ y, mem y I → mem (succSet hZFC y) I

private lemma eval_IsInductive_dfn (hZFC : ModelsZFC M mem) (I : M) :
    evalForm Eq mem ![I] Empty.elim IsInductive.dfn ↔ IsInductiveModel hZFC I := by
  unfold IsInductive.dfn IsInductiveModel
  change (∀ e, evalForm Eq mem (e :> ![I]) Empty.elim _) ∧
    evalForm Eq mem ![I] Empty.elim (Semiformula.ballMem #0 _) ↔ _
  rw [evalForm_ballMem]
  refine and_congr ?_ ?_
  · simp only [evalForm_imply, evalForm_subst, evalForm_op_mem]
    have h1 : ∀ e, evalForm Eq mem (fun i => evalTerm (e :> ![I]) Empty.elim ((#0 :> ![]) i))
        Empty.elim isEmpty ↔ e = emptySet hZFC := fun e => by
      have hb : (fun i : Fin 1 => evalTerm (e :> ![I]) Empty.elim ((#0 :> ![]) i)) = ![e] := by
        funext i; fin_cases i; rfl
      rw [hb]; exact eq_emptySet_iff hZFC e
    simp only [h1, forall_eq]; rfl
  · apply forall_congr'; intro y
    apply imp_congr Iff.rfl
    change (∀ y', evalForm Eq mem (y' :> y :> ![I]) Empty.elim _) ↔ _
    simp only [evalForm_imply, evalForm_subst, evalForm_op_mem]
    have h2 : ∀ y', evalForm Eq mem (fun i => evalTerm (y' :> y :> ![I]) Empty.elim ((#0 :> #1 :> ![]) i))
        Empty.elim succ.dfn ↔ y' = succSet hZFC y := fun y' => by
      have hb : (fun i : Fin 2 => evalTerm (y' :> y :> ![I]) Empty.elim ((#0 :> #1 :> ![]) i)) = ![y', y] := by
        funext i; fin_cases i <;> rfl
      rw [hb]; exact eval_succ_dfn hZFC y' y
    simp only [h2, forall_eq]; rfl

private lemma exists_ωSet (hZFC : ModelsZFC M mem) :
    ∃ ω : M, ∀ x, mem x ω ↔ ∀ I, IsInductiveModel hZFC I → mem x I := by
  obtain ⟨I₀, h0, hs⟩ := zfc_infinity hZFC
  have hI₀ : IsInductiveModel hZFC I₀ :=
    ⟨h0 (emptySet hZFC) (not_mem_emptySet hZFC),
     fun y hy => hs y hy (succSet hZFC y) (mem_succSet hZFC y)⟩
  let φ : SetTheorySemiproposition 1 := “x. ∀ I, !(Rewriting.emb IsInductive.dfn) I → x ∈ I”
  obtain ⟨ω, hω⟩ := zfc_sep hZFC φ (fun _ => I₀) I₀
  refine ⟨ω, fun x => (hω x).trans ?_⟩
  have hφ : evalForm Eq mem ![x] (fun _ => I₀) φ ↔ ∀ I, IsInductiveModel hZFC I → mem x I := by
    dsimp only [φ]
    change (∀ I, evalForm Eq mem (I :> ![x]) (fun _ => I₀) _) ↔ _
    apply forall_congr'; intro I
    rw [evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
    have hb : (fun i : Fin 1 => evalTerm (I :> ![x]) (fun _ : ℕ => I₀) (((#0 : Semiterm ℒₛₑₜ ℕ 2) :> ![]) i)) = ![I] := by
      funext i; fin_cases i; rfl
    rw [hb]
    exact imp_congr (eval_IsInductive_dfn hZFC I) Iff.rfl
  rw [hφ]
  exact ⟨And.right, fun h => ⟨h I₀ hI₀, h⟩⟩

private noncomputable def ωSet (hZFC : ModelsZFC M mem) : M :=
  (exists_ωSet hZFC).choose

private lemma mem_ωSet (hZFC : ModelsZFC M mem) (x : M) :
    mem x (ωSet hZFC) ↔ ∀ I, IsInductiveModel hZFC I → mem x I :=
  (exists_ωSet hZFC).choose_spec x

private lemma eval_isω (hZFC : ModelsZFC M mem) (ω : M) :
    evalForm Eq mem ![ω] Empty.elim isω ↔ ω = ωSet hZFC := by
  unfold isω
  have hbody : ∀ x, evalForm Eq mem (x :> ![ω]) Empty.elim
      (“∀ I, !IsInductive.dfn I → #1 ∈ I”) ↔ ∀ I, IsInductiveModel hZFC I → mem x I := by
    intro x
    change (∀ I, evalForm Eq mem (I :> x :> ![ω]) Empty.elim _) ↔ _
    apply forall_congr'; intro I
    rw [evalForm_imply, evalForm_subst, evalForm_op_mem]
    have hb : (fun i : Fin 1 => evalTerm (I :> x :> ![ω]) Empty.elim ((#0 :> ![]) i)) = ![I] := by
      funext i; fin_cases i; rfl
    rw [hb]
    exact imp_congr (eval_IsInductive_dfn hZFC I) Iff.rfl
  constructor
  · intro h
    apply zfc_ext hZFC
    intro x
    have hx := h x
    rw [evalForm_iff, evalForm_op_mem] at hx
    exact (hx.trans (hbody x)).trans (mem_ωSet hZFC x).symm
  · rintro rfl x
    rw [evalForm_iff, evalForm_op_mem]
    exact (mem_ωSet hZFC x).trans (hbody x).symm

private lemma emptySet_mem_ω (hZFC : ModelsZFC M mem) : mem (emptySet hZFC) (ωSet hZFC) :=
  (mem_ωSet hZFC _).mpr fun _ hI => hI.1

private lemma succSet_mem_ω (hZFC : ModelsZFC M mem) {x : M} (hx : mem x (ωSet hZFC)) :
    mem (succSet hZFC x) (ωSet hZFC) :=
  (mem_ωSet hZFC _).mpr fun I hI => hI.2 x ((mem_ωSet hZFC x).mp hx I hI)

private lemma ω_ind (hZFC : ModelsZFC M mem) (φ : SetTheorySemiproposition 1) (e : ℕ → M)
    (h0 : evalForm Eq mem ![emptySet hZFC] e φ)
    (hs : ∀ t, mem t (ωSet hZFC) → evalForm Eq mem ![t] e φ →
      evalForm Eq mem ![succSet hZFC t] e φ) :
    ∀ t, mem t (ωSet hZFC) → evalForm Eq mem ![t] e φ := by
  obtain ⟨I, hI⟩ := zfc_sep hZFC φ e (ωSet hZFC)
  have hind : IsInductiveModel hZFC I := by
    refine ⟨(hI _).mpr ⟨emptySet_mem_ω hZFC, h0⟩, fun y hy => ?_⟩
    obtain ⟨hyω, hyφ⟩ := (hI y).mp hy
    exact (hI _).mpr ⟨succSet_mem_ω hZFC hyω, hs y hyω hyφ⟩
  intro t ht
  exact ((hI t).mp ((mem_ωSet hZFC t).mp ht I hind)).2

private lemma not_mem_two_cycle (hZFC : ModelsZFC M mem) {x y : M}
    (hxy : mem x y) (hyx : mem y x) : False := by
  obtain ⟨z, hz, hmin⟩ := zfc_foundation hZFC ((mem_doubletonSet hZFC x y x).mpr (Or.inl rfl))
  rcases (mem_doubletonSet hZFC x y z).mp hz with hzx | hzy
  · subst hzx
    exact hmin y ((mem_doubletonSet hZFC z y y).mpr (Or.inr rfl)) hyx
  · subst hzy
    exact hmin x ((mem_doubletonSet hZFC x z x).mpr (Or.inl rfl)) hxy

private lemma succSet_ne_emptySet (hZFC : ModelsZFC M mem) (x : M) :
    succSet hZFC x ≠ emptySet hZFC := fun h =>
  not_mem_emptySet hZFC x (h ▸ (mem_succSet hZFC x x).mpr (Or.inl rfl))

private lemma succSet_inj (hZFC : ModelsZFC M mem) {x y : M}
    (h : succSet hZFC x = succSet hZFC y) : x = y := by
  have hx : x = y ∨ mem x y := (mem_succSet hZFC y x).mp (h ▸ (mem_succSet hZFC x x).mpr (Or.inl rfl))
  have hy : y = x ∨ mem y x := (mem_succSet hZFC x y).mp (h.symm ▸ (mem_succSet hZFC y y).mpr (Or.inl rfl))
  rcases hx with rfl | hxy
  · rfl
  · rcases hy with rfl | hyx
    · rfl
    · exact (not_mem_two_cycle hZFC hxy hyx).elim

private lemma ω_zero_or_succ (hZFC : ModelsZFC M mem) {t : M} (ht : mem t (ωSet hZFC)) :
    t = emptySet hZFC ∨ ∃ u, mem u (ωSet hZFC) ∧ t = succSet hZFC u := by
  let φ : SetTheorySemiproposition 1 :=
    “t. t = &0 ∨ ∃ u ∈ &1, !(Rewriting.emb succ.dfn) t u”
  let e : ℕ → M := fun k => if k = 0 then emptySet hZFC else ωSet hZFC
  have hφ : ∀ x, evalForm Eq mem ![x] e φ ↔
      x = emptySet hZFC ∨ ∃ u, mem u (ωSet hZFC) ∧ x = succSet hZFC u := fun x => by
    dsimp only [φ]
    change evalForm Eq mem ![x] e _ ∨ evalForm Eq mem ![x] e (Semiformula.bexsMem _ _) ↔ _
    rw [evalForm_op_eq, evalForm_bexsMem]
    apply or_congr Iff.rfl
    apply exists_congr; intro u
    apply and_congr_right; intro _
    rw [evalForm_subst, evalForm_emb]
    have hb : (fun i : Fin 2 => evalTerm (u :> ![x]) e ((#1 :> #0 :> ![]) i)) = ![x, u] := by
      funext i; fin_cases i <;> rfl
    rw [hb]
    exact eval_succ_dfn hZFC x u
  refine (hφ t).mp (ω_ind hZFC φ e ?_ ?_ t ht)
  · exact (hφ _).mpr (Or.inl rfl)
  · intro s hs _
    exact (hφ _).mpr (Or.inr ⟨s, hs, rfl⟩)

-- Range, functionSet, and valueSet
private lemma exists_rangeSet (hZFC : ModelsZFC M mem) (R : M) :
    ∃ r : M, ∀ y, mem y r ↔ ∃ x, mem (kpairSet hZFC x y) R := by
  let φ : SetTheorySemiproposition 1 :=
    “y. ∃ x, ∃ p, !(Rewriting.emb kpair.dfn) p x y ∧ p ∈ &0”
  obtain ⟨r, hr⟩ := zfc_sep hZFC φ (fun _ => R) (sUnionSet hZFC (sUnionSet hZFC R))
  refine ⟨r, fun y => (hr y).trans ?_⟩
  have hφ : evalForm Eq mem ![y] (fun _ => R) φ ↔ ∃ x, mem (kpairSet hZFC x y) R := by
    dsimp only [φ]
    change (∃ x p, evalForm Eq mem (p :> x :> ![y]) (fun _ => R) _ ∧
      evalForm Eq mem (p :> x :> ![y]) (fun _ => R) _) ↔ _
    constructor
    · rintro ⟨x, p, hp, hpR⟩
      rw [evalForm_subst, evalForm_emb] at hp
      rw [evalForm_op_mem] at hpR
      have hb : (fun i : Fin 3 => evalTerm (p :> x :> ![y]) (fun _ : ℕ => R)
          (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) =
          ![p, x, y] := by funext i; fin_cases i <;> rfl
      rw [hb] at hp
      exact ⟨x, (eval_kpair_dfn hZFC p x y).mp hp ▸ hpR⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, kpairSet hZFC x y, ?_, ?_⟩
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC x y :> x :> ![y]) (fun _ : ℕ => R)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) =
            ![kpairSet hZFC x y, x, y] := by funext i; fin_cases i <;> rfl
        rw [hb]; exact (eval_kpair_dfn hZFC _ x y).mpr rfl
      · rw [evalForm_op_mem]; exact hx
  rw [hφ]
  constructor
  · exact And.right
  · rintro ⟨x, hx⟩
    refine ⟨?_, x, hx⟩
    rw [mem_sUnionSet hZFC]
    refine ⟨doubletonSet hZFC x y, ?_, (mem_doubletonSet hZFC x y y).mpr (Or.inr rfl)⟩
    rw [mem_sUnionSet hZFC]
    exact ⟨kpairSet hZFC x y, hx, (mem_doubletonSet hZFC _ _ _).mpr (Or.inr rfl)⟩

private noncomputable def rangeSet (hZFC : ModelsZFC M mem) (R : M) : M :=
  (exists_rangeSet hZFC R).choose

private lemma mem_rangeSet (hZFC : ModelsZFC M mem) (R y : M) :
    mem y (rangeSet hZFC R) ↔ ∃ x, mem (kpairSet hZFC x y) R :=
  (exists_rangeSet hZFC R).choose_spec y

private lemma eval_range_dfn (hZFC : ModelsZFC M mem) (r R : M) :
    evalForm Eq mem ![r, R] Empty.elim range.dfn ↔ r = rangeSet hZFC R := by
  unfold range.dfn
  have hiff : ∀ y, (evalForm Eq mem (y :> ![r, R]) Empty.elim
      ((∀¹ (“#0 = #1” 🡒 ∀¹ (“#0 = #3” 🡒 “#1 ∈ #0”))) 🡘
       (∃¹ (∀¹ ((kpair.dfn.nestFormulaeFunc ![“#0 = #1”, “#0 = #2”]) 🡒 ∀¹ (“#0 = #5” 🡒 “#1 ∈ #0”)))))) ↔
      (mem y r ↔ ∃ x, mem (kpairSet hZFC x y) R) := by
    intro y
    rw [evalForm_iff]
    refine iff_congr ?_ ?_
    · exact evalForm_faf_mem mem (y :> ![r, R]) Empty.elim _ _ y r
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
    · apply exists_congr; intro x
      exact evalForm_faf_mem mem (x :> y :> ![r, R]) Empty.elim _ _ (kpairSet hZFC x y) R
        (fun k => by
          rw [evalForm_nestFormulaeFunc_unique mem k (x :> y :> ![r, R]) Empty.elim kpair.dfn _ ![x, y]]
          · exact eval_kpair_dfn hZFC k x y
          · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _)
        (fun _ => evalForm_op_eq mem _ _ _ _)
  change (∀ y, _) ↔ _
  simp only [hiff]
  constructor
  · intro h
    apply zfc_ext hZFC
    intro y
    exact (h y).trans (mem_rangeSet hZFC R y).symm
  · rintro rfl y
    exact mem_rangeSet hZFC R y

private def IsFuncModel (hZFC : ModelsZFC M mem) (f X Y : M) : Prop :=
  (∀ p, mem p f → mem p (prodSet hZFC X Y)) ∧
  (∀ x, mem x X → ∃! y, mem (kpairSet hZFC x y) f)

private lemma exists_functionSet (hZFC : ModelsZFC M mem) (Y X : M) :
    ∃ F : M, ∀ f, mem f F ↔ IsFuncModel hZFC f X Y := by
  let φ : SetTheorySemiproposition 1 :=
    “f. ∀ x ∈ &0, ∃! y, ∃ p, !(Rewriting.emb kpair.dfn) p x y ∧ p ∈ f”
  obtain ⟨F, hF⟩ := zfc_sep hZFC φ (fun _ => X) (powerSet hZFC (prodSet hZFC X Y))
  refine ⟨F, fun f => (hF f).trans ?_⟩
  rw [mem_powerSet hZFC]
  apply and_congr_right; intro _
  dsimp only [φ]
  rw [evalForm_ballMem]
  apply forall_congr'; intro x
  apply imp_congr Iff.rfl
  rw [evalForm_existsUnique]
  apply existsUnique_congr
  intro y
  change (∃ p, evalForm Eq mem (p :> y :> x :> ![f]) (fun _ => X) _ ∧
    evalForm Eq mem (p :> y :> x :> ![f]) (fun _ => X) _) ↔ _
  constructor
  · rintro ⟨p, hp, hpf⟩
    rw [evalForm_subst, evalForm_emb] at hp
    rw [evalForm_op_mem] at hpf
    have hb : (fun i : Fin 3 => evalTerm (p :> y :> x :> ![f]) (fun _ : ℕ => X)
        (((#0 : Semiterm ℒₛₑₜ ℕ 4) :> #2 :> #1 :> ![]) i)) =
        ![p, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb] at hp
    exact (eval_kpair_dfn hZFC p x y).mp hp ▸ hpf
  · intro hxy
    refine ⟨kpairSet hZFC x y, ?_, ?_⟩
    · rw [evalForm_subst, evalForm_emb]
      have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC x y :> y :> x :> ![f]) (fun _ : ℕ => X)
          (((#0 : Semiterm ℒₛₑₜ ℕ 4) :> #2 :> #1 :> ![]) i)) =
          ![kpairSet hZFC x y, x, y] := by funext i; fin_cases i <;> rfl
      rw [hb]; exact (eval_kpair_dfn hZFC _ x y).mpr rfl
    · rw [evalForm_op_mem]; exact hxy

private noncomputable def functionSet (hZFC : ModelsZFC M mem) (Y X : M) : M :=
  (exists_functionSet hZFC Y X).choose

private lemma mem_functionSet (hZFC : ModelsZFC M mem) (Y X f : M) :
    mem f (functionSet hZFC Y X) ↔ IsFuncModel hZFC f X Y :=
  (exists_functionSet hZFC Y X).choose_spec f

private lemma eval_function_dfn (hZFC : ModelsZFC M mem) (F Y X : M) :
    evalForm Eq mem ![F, Y, X] Empty.elim function.dfn ↔ F = functionSet hZFC Y X := by
  unfold function.dfn
  have hiff : ∀ f, evalForm Eq mem (f :> ![F, Y, X]) Empty.elim
      ((∀¹ (“#0 = #1” 🡒 ∀¹ (“#0 = #3” 🡒 “#1 ∈ #0”))) 🡘
       (isSubsetOf.nestFormulae ![“#0 = #1”, prod.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #3”]] ⋏
        (∀¹ (“#0 = #4” 🡒 Semiformula.ballMem #0 (∃¹!
          (∀¹ ((kpair.dfn.nestFormulaeFunc ![“#0 = #2”, “#0 = #1”]) 🡒 ∀¹ (“#0 = #5” 🡒 “#1 ∈ #0”)))))))) ↔
      (mem f F ↔ IsFuncModel hZFC f X Y) := by
    intro f
    rw [evalForm_iff]
    refine iff_congr ?_ (and_congr ?_ ?_)
    · exact evalForm_faf_mem mem (f :> ![F, Y, X]) Empty.elim _ _ f F
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
    · rw [evalForm_nestFormulae_unique mem (f :> ![F, Y, X]) Empty.elim isSubsetOf _ ![f, prodSet hZFC X Y]]
      · unfold isSubsetOf
        rw [evalForm_ballMem]
        apply forall_congr'; intro p
        exact imp_congr Iff.rfl (evalForm_op_mem mem _ _ _ _)
      · intro i a; fin_cases i
        · exact evalForm_op_eq mem _ _ _ _
        · change evalForm Eq mem (a :> f :> ![F, Y, X]) Empty.elim
            (prod.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #3”]) ↔ a = prodSet hZFC X Y
          rw [evalForm_nestFormulaeFunc_unique mem a (f :> ![F, Y, X]) Empty.elim prod.dfn _ ![X, Y]]
          · exact eval_prod_dfn hZFC a X Y
          · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _
    · rw [evalForm_faf_ball mem (f :> ![F, Y, X]) Empty.elim _ _ X (fun _ => evalForm_op_eq mem _ _ _ _)]
      apply forall_congr'; intro x
      apply imp_congr Iff.rfl
      rw [evalForm_existsUnique]
      apply existsUnique_congr; intro y
      exact evalForm_faf_mem mem (y :> x :> X :> f :> ![F, Y, X]) Empty.elim _ _ (kpairSet hZFC x y) f
        (fun k => by
          rw [evalForm_nestFormulaeFunc_unique mem k (y :> x :> X :> f :> ![F, Y, X]) Empty.elim kpair.dfn _ ![x, y]]
          · exact eval_kpair_dfn hZFC k x y
          · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
        (fun _ => evalForm_op_eq mem _ _ _ _)
  change (∀ f, _) ↔ _
  simp only [hiff]
  constructor
  · intro h
    apply zfc_ext hZFC
    intro f
    exact (h f).trans (mem_functionSet hZFC Y X f).symm
  · rintro rfl f
    exact mem_functionSet hZFC Y X f

private lemma eval_IsFunction_dfn (hZFC : ModelsZFC M mem) (f : M) :
    evalForm Eq mem ![f] Empty.elim IsFunction.dfn ↔ ∃ X Y, IsFuncModel hZFC f X Y := by
  unfold IsFunction.dfn
  apply exists_congr; intro X
  apply exists_congr; intro Y
  refine (evalForm_faf_mem mem (Y :> X :> ![f]) Empty.elim _ _ f (functionSet hZFC Y X)
    (fun _ => evalForm_op_eq mem _ _ _ _) (fun F => by
      rw [evalForm_nestFormulaeFunc_unique mem F (f :> Y :> X :> ![f]) Empty.elim function.dfn _ ![Y, X]]
      · exact eval_function_dfn hZFC F Y X
      · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)).trans ?_
  exact mem_functionSet hZFC Y X f

private lemma exists_valueSet (hZFC : ModelsZFC M mem) (f x : M) :
    ∃ v : M, ∀ z, mem z v ↔
      mem z (sUnionSet hZFC (rangeSet hZFC f)) ∧ ∃ y, mem z y ∧ mem (kpairSet hZFC x y) f := by
  let φ : SetTheorySemiproposition 1 :=
    “z. ∃ y, z ∈ y ∧ ∃ p, !(Rewriting.emb kpair.dfn) p &0 y ∧ p ∈ &1”
  obtain ⟨v, hv⟩ := zfc_sep hZFC φ (fun k => if k = 0 then x else f)
    (sUnionSet hZFC (rangeSet hZFC f))
  refine ⟨v, fun z => (hv z).trans (and_congr_right fun _ => ?_)⟩
  dsimp only [φ]
  apply exists_congr; intro y
  refine and_congr (evalForm_op_mem mem _ _ _ _) ?_
  constructor
  · rintro ⟨p, hp, hpf⟩
    rw [evalForm_subst, evalForm_emb] at hp
    rw [evalForm_op_mem] at hpf
    have hb : (fun i : Fin 3 => evalTerm (p :> y :> ![z]) (fun k => if k = 0 then x else f) ((#0 :> &0 :> #1 :> ![]) i)) =
        ![p, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb] at hp
    exact (eval_kpair_dfn hZFC p x y).mp hp ▸ hpf
  · intro hxy
    refine ⟨kpairSet hZFC x y, ?_, ?_⟩
    · rw [evalForm_subst, evalForm_emb]
      have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC x y :> y :> ![z]) (fun k => if k = 0 then x else f) ((#0 :> &0 :> #1 :> ![]) i)) =
          ![kpairSet hZFC x y, x, y] := by funext i; fin_cases i <;> rfl
      rw [hb]; exact (eval_kpair_dfn hZFC _ x y).mpr rfl
    · rw [evalForm_op_mem]; exact hxy

private noncomputable def valueSet (hZFC : ModelsZFC M mem) (f x : M) : M :=
  (exists_valueSet hZFC f x).choose

private lemma mem_valueSet (hZFC : ModelsZFC M mem) (f x z : M) :
    mem z (valueSet hZFC f x) ↔
      mem z (sUnionSet hZFC (rangeSet hZFC f)) ∧ ∃ y, mem z y ∧ mem (kpairSet hZFC x y) f :=
  (exists_valueSet hZFC f x).choose_spec z

private lemma valueSet_eq_of_unique (hZFC : ModelsZFC M mem) {f x y : M}
    (hxy : mem (kpairSet hZFC x y) f) (huniq : ∀ y', mem (kpairSet hZFC x y') f → y' = y) :
    valueSet hZFC f x = y := by
  apply zfc_ext hZFC
  intro z
  rw [mem_valueSet hZFC]
  constructor
  · rintro ⟨_, y', hzy', hxy'⟩
    rwa [huniq y' hxy'] at hzy'
  · intro hzy
    refine ⟨?_, y, hzy, hxy⟩
    rw [mem_sUnionSet hZFC]
    exact ⟨y, (mem_rangeSet hZFC f y).mpr ⟨x, hxy⟩, hzy⟩

private lemma valueSet_mem_codomain (hZFC : ModelsZFC M mem) {f X Y x : M}
    (hf : IsFuncModel hZFC f X Y) (hx : mem x X) :
    mem (valueSet hZFC f x) Y ∧ mem (kpairSet hZFC x (valueSet hZFC f x)) f := by
  obtain ⟨y, hy, huniq⟩ := hf.2 x hx
  have hv : valueSet hZFC f x = y := valueSet_eq_of_unique hZFC hy huniq
  rw [hv]
  obtain ⟨x', _, y', hy'Y, hEq⟩ := (mem_prodSet hZFC X Y _).mp (hf.1 _ hy)
  have ⟨_, hyEq⟩ := kpairSet_inj hZFC hEq
  exact ⟨hyEq ▸ hy'Y, hy⟩

private lemma eval_value_dfn (hZFC : ModelsZFC M mem) (v f x : M) :
    evalForm Eq mem ![v, f, x] Empty.elim value.dfn ↔ v = valueSet hZFC f x := by
  unfold value.dfn
  have hiff : ∀ z, evalForm Eq mem (z :> ![v, f, x]) Empty.elim
      ((∀¹ (“#0 = #1” 🡒 ∀¹ (“#0 = #3” 🡒 “#1 ∈ #0”))) 🡘
       ((∀¹ (“#0 = #1” 🡒 ∀¹ ((sUnion.dfn.nestFormulaeFunc ![range.dfn.nestFormulaeFunc ![“#0 = #4”]]) 🡒 “#1 ∈ #0”))) ⋏
        (∃¹ ((∀¹ (“#0 = #2” 🡒 ∀¹ (“#0 = #2” 🡒 “#1 ∈ #0”))) ⋏
             (∀¹ ((kpair.dfn.nestFormulaeFunc ![“#0 = #5”, “#0 = #1”]) 🡒 ∀¹ (“#0 = #5” 🡒 “#1 ∈ #0”))))))) ↔
      (mem z v ↔ mem z (sUnionSet hZFC (rangeSet hZFC f)) ∧ ∃ y, mem z y ∧ mem (kpairSet hZFC x y) f) := by
    intro z
    rw [evalForm_iff]
    refine iff_congr ?_ (and_congr ?_ ?_)
    · exact evalForm_faf_mem mem (z :> ![v, f, x]) Empty.elim _ _ z v
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
    · exact evalForm_faf_mem mem (z :> ![v, f, x]) Empty.elim _ _ z (sUnionSet hZFC (rangeSet hZFC f))
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun u => by
          rw [evalForm_nestFormulaeFunc_unique mem u (z :> z :> ![v, f, x]) Empty.elim sUnion.dfn _ ![rangeSet hZFC f]]
          · exact eval_sUnion_dfn hZFC u (rangeSet hZFC f)
          · intro i r; fin_cases i
            change evalForm Eq mem (r :> z :> z :> ![v, f, x]) Empty.elim
              (range.dfn.nestFormulaeFunc ![“#0 = #4”]) ↔ r = rangeSet hZFC f
            rw [evalForm_nestFormulaeFunc_unique mem r (z :> z :> ![v, f, x]) Empty.elim range.dfn _ ![f]]
            · exact eval_range_dfn hZFC r f
            · intro j b; fin_cases j; exact evalForm_op_eq mem _ _ _ _)
    · apply exists_congr; intro y
      refine and_congr ?_ ?_
      · exact evalForm_faf_mem mem (y :> z :> ![v, f, x]) Empty.elim _ _ z y
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
      · exact evalForm_faf_mem mem (y :> z :> ![v, f, x]) Empty.elim _ _ (kpairSet hZFC x y) f
          (fun k => by
            rw [evalForm_nestFormulaeFunc_unique mem k (y :> z :> ![v, f, x]) Empty.elim kpair.dfn _ ![x, y]]
            · exact eval_kpair_dfn hZFC k x y
            · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
          (fun _ => evalForm_op_eq mem _ _ _ _)
  change (∀ z, _) ↔ _
  simp only [hiff]
  constructor
  · intro h
    apply zfc_ext hZFC
    intro z
    exact (h z).trans (mem_valueSet hZFC f x z).symm
  · rintro rfl z
    exact mem_valueSet hZFC f x z

-- Numerals in `(M, mem)`
private noncomputable def numeralSet (hZFC : ModelsZFC M mem) : ℕ → M
  | 0 => emptySet hZFC
  | k + 1 => succSet hZFC (numeralSet hZFC k)

private lemma eval_numeral (hZFC : ModelsZFC M mem) :
    ∀ (k : ℕ) (x : M), evalForm Eq mem ![x] Empty.elim (numeral k) ↔ x = numeralSet hZFC k
  | 0, x => eq_emptySet_iff hZFC x
  | k + 1, x => by
    unfold numeral
    rw [evalForm_nestFormulaeFunc_unique mem x ![] Empty.elim succ.dfn _ ![numeralSet hZFC k]]
    · exact eval_succ_dfn hZFC x (numeralSet hZFC k)
    · intro i a; fin_cases i
      exact eval_numeral hZFC k a

private lemma numeralSet_mem_ω (hZFC : ModelsZFC M mem) :
    ∀ k : ℕ, mem (numeralSet hZFC k) (ωSet hZFC)
  | 0 => emptySet_mem_ω hZFC
  | k + 1 => succSet_mem_ω hZFC (numeralSet_mem_ω hZFC k)

private lemma mem_numeralSet_iff (hZFC : ModelsZFC M mem) :
    ∀ (k : ℕ) (x : M), mem x (numeralSet hZFC k) ↔ ∃ j < k, x = numeralSet hZFC j
  | 0, x => by
    simp only [numeralSet, not_mem_emptySet, Nat.not_lt_zero, false_and, exists_false]
  | k + 1, x => by
    simp only [numeralSet, mem_succSet, mem_numeralSet_iff hZFC k]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inr ⟨j, hlt, rfl⟩
      · exact Or.inl rfl

private lemma numeralSet_inj (hZFC : ModelsZFC M mem) :
    ∀ {j k : ℕ}, numeralSet hZFC j = numeralSet hZFC k → j = k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (succSet_ne_emptySet hZFC _ h.symm).elim
  | _ + 1, 0, h => (succSet_ne_emptySet hZFC _ h).elim
  | _ + 1, _ + 1, h => congrArg Nat.succ (numeralSet_inj hZFC (succSet_inj hZFC h))

-- ## Layer 4: Interpreting `Constant14` definitions inside `(M, mem) ⊧ 𝗭𝗙𝗖`

private noncomputable def integersSet (hZFC : ModelsZFC M mem) : M :=
  prodSet hZFC (numeralSet hZFC 2) (ωSet hZFC)

private lemma eval_integers (hZFC : ModelsZFC M mem) (Z : M) :
    evalForm Eq mem ![Z] Empty.elim integers ↔ Z = integersSet hZFC := by
  unfold integers
  exact evalForm_faf_eq mem ![Z] Empty.elim _ _ Z (integersSet hZFC)
    (fun _ => evalForm_op_eq mem _ _ _ _)
    (fun p => by
      rw [evalForm_nestFormulaeFunc_unique mem p (Z :> ![Z]) Empty.elim prod.dfn _
        ![numeralSet hZFC 2, ωSet hZFC]]
      · exact eval_prod_dfn hZFC p (numeralSet hZFC 2) (ωSet hZFC)
      · intro i a; fin_cases i
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            ((numeral 2).nestFormulaeFunc ![]) ↔ a = numeralSet hZFC 2
          rw [evalForm_nestFormulaeFunc_unique mem a (Z :> ![Z]) Empty.elim (numeral 2) _ ![]]
          · exact eval_numeral hZFC 2 a
          · intro j; exact j.elim0
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            (isω.nestFormulaeFunc ![]) ↔ a = ωSet hZFC
          rw [evalForm_nestFormulaeFunc_unique mem a (Z :> ![Z]) Empty.elim isω _ ![]]
          · exact eval_isω hZFC a
          · intro j; exact j.elim0)

private lemma mem_integersSet_iff (hZFC : ModelsZFC M mem) (z : M) :
    mem z (integersSet hZFC) ↔
      ∃ k, mem k (ωSet hZFC) ∧
        (z = kpairSet hZFC (numeralSet hZFC 0) k ∨ z = kpairSet hZFC (numeralSet hZFC 1) k) := by
  unfold integersSet
  rw [mem_prodSet hZFC]
  constructor
  · rintro ⟨s, hs, k, hk, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (mem_numeralSet_iff hZFC 2 s).mp hs
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact ⟨k, hk, Or.inl rfl⟩
    · exact ⟨k, hk, Or.inr rfl⟩
  · rintro ⟨k, hk, rfl | rfl⟩
    · exact ⟨numeralSet hZFC 0, (mem_numeralSet_iff hZFC 2 _).mpr ⟨0, by omega, rfl⟩, k, hk, rfl⟩
    · exact ⟨numeralSet hZFC 1, (mem_numeralSet_iff hZFC 2 _).mpr ⟨1, by omega, rfl⟩, k, hk, rfl⟩

private noncomputable def integerZeroSet (hZFC : ModelsZFC M mem) : M :=
  kpairSet hZFC (numeralSet hZFC 0) (numeralSet hZFC 0)

private lemma integerZeroSet_mem (hZFC : ModelsZFC M mem) :
    mem (integerZeroSet hZFC) (integersSet hZFC) :=
  (mem_integersSet_iff hZFC _).mpr ⟨numeralSet hZFC 0, numeralSet_mem_ω hZFC 0, Or.inl rfl⟩

private lemma eval_integerZero (hZFC : ModelsZFC M mem) (z : M) :
    evalForm Eq mem ![z] Empty.elim integerZero ↔ z = integerZeroSet hZFC := by
  unfold integerZero
  exact evalForm_faf_eq mem ![z] Empty.elim _ _ z (integerZeroSet hZFC)
    (fun _ => evalForm_op_eq mem _ _ _ _)
    (fun k => by
      rw [evalForm_nestFormulaeFunc_unique mem k (z :> ![z]) Empty.elim kpair.dfn _
        ![numeralSet hZFC 0, numeralSet hZFC 0]]
      · exact eval_kpair_dfn hZFC k (numeralSet hZFC 0) (numeralSet hZFC 0)
      · intro i a; fin_cases i <;>
        · change evalForm Eq mem (a :> z :> ![z]) Empty.elim
            ((numeral 0).nestFormulaeFunc ![]) ↔ a = numeralSet hZFC 0
          rw [evalForm_nestFormulaeFunc_unique mem a (z :> ![z]) Empty.elim (numeral 0) _ ![]]
          · exact eval_numeral hZFC 0 a
          · intro j; exact j.elim0)

private noncomputable def configSetVal (hZFC : ModelsZFC M mem) (n : ℕ) : M :=
  prodSet hZFC (numeralSet hZFC n)
    (prodSet hZFC (integersSet hZFC) (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)))

private lemma eval_configSet (hZFC : ModelsZFC M mem) (n : ℕ) (Z : M) :
    evalForm Eq mem ![Z] Empty.elim (configSet n) ↔ Z = configSetVal hZFC n := by
  unfold configSet
  exact evalForm_faf_eq mem ![Z] Empty.elim _ _ Z (configSetVal hZFC n)
    (fun _ => evalForm_op_eq mem _ _ _ _)
    (fun p => by
      rw [evalForm_nestFormulaeFunc_unique mem p (Z :> ![Z]) Empty.elim prod.dfn _
        ![numeralSet hZFC n,
          prodSet hZFC (integersSet hZFC) (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC))]]
      · exact eval_prod_dfn hZFC p _ _
      · intro i a; fin_cases i
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            ((numeral n).nestFormulaeFunc ![]) ↔ a = numeralSet hZFC n
          rw [evalForm_nestFormulaeFunc_unique mem a (Z :> ![Z]) Empty.elim (numeral n) _ ![]]
          · exact eval_numeral hZFC n a
          · intro j; exact j.elim0
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            (prod.dfn.nestFormulaeFunc ![integers.nestFormulaeFunc ![],
              function.dfn.nestFormulaeFunc ![(numeral 2).nestFormulaeFunc ![], integers.nestFormulaeFunc ![]]]) ↔ _
          rw [evalForm_nestFormulaeFunc_unique mem a (Z :> ![Z]) Empty.elim prod.dfn _
            ![integersSet hZFC, functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)]]
          · exact eval_prod_dfn hZFC a _ _
          · intro j b; fin_cases j
            · change evalForm Eq mem (b :> Z :> ![Z]) Empty.elim
                (integers.nestFormulaeFunc ![]) ↔ b = integersSet hZFC
              rw [evalForm_nestFormulaeFunc_unique mem b (Z :> ![Z]) Empty.elim integers _ ![]]
              · exact eval_integers hZFC b
              · intro l; exact l.elim0
            · change evalForm Eq mem (b :> Z :> ![Z]) Empty.elim
                (function.dfn.nestFormulaeFunc ![(numeral 2).nestFormulaeFunc ![], integers.nestFormulaeFunc ![]]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem b (Z :> ![Z]) Empty.elim function.dfn _
                ![numeralSet hZFC 2, integersSet hZFC]]
              · exact eval_function_dfn hZFC b _ _
              · intro l c; fin_cases l
                · change evalForm Eq mem (c :> Z :> ![Z]) Empty.elim
                    ((numeral 2).nestFormulaeFunc ![]) ↔ c = numeralSet hZFC 2
                  rw [evalForm_nestFormulaeFunc_unique mem c (Z :> ![Z]) Empty.elim (numeral 2) _ ![]]
                  · exact eval_numeral hZFC 2 c
                  · intro r; exact r.elim0
                · change evalForm Eq mem (c :> Z :> ![Z]) Empty.elim
                    (integers.nestFormulaeFunc ![]) ↔ c = integersSet hZFC
                  rw [evalForm_nestFormulaeFunc_unique mem c (Z :> ![Z]) Empty.elim integers _ ![]]
                  · exact eval_integers hZFC c
                  · intro r; exact r.elim0)

-- Integer successor and predecessor
private noncomputable def integerSuccSet (hZFC : ModelsZFC M mem) (z : M) : M := by
  classical
  exact if hz : mem z (integersSet hZFC) then
    if pi1Set hZFC z = numeralSet hZFC 0 then
      kpairSet hZFC (numeralSet hZFC 0) (succSet hZFC (pi2Set hZFC z))
    else if h0 : pi2Set hZFC z = numeralSet hZFC 0 then
      integerZeroSet hZFC
    else
      if hu : ∃ u, mem u (ωSet hZFC) ∧ pi2Set hZFC z = succSet hZFC u then
        kpairSet hZFC (numeralSet hZFC 1) hu.choose
      else integerZeroSet hZFC
  else integerZeroSet hZFC

private lemma integerSuccSet_zero (hZFC : ModelsZFC M mem) {k : M} (hk : mem k (ωSet hZFC)) :
    integerSuccSet hZFC (kpairSet hZFC (numeralSet hZFC 0) k) =
      kpairSet hZFC (numeralSet hZFC 0) (succSet hZFC k) := by
  classical
  have hz : mem (kpairSet hZFC (numeralSet hZFC 0) k) (integersSet hZFC) :=
    (mem_integersSet_iff hZFC _).mpr ⟨k, hk, Or.inl rfl⟩
  unfold integerSuccSet
  rw [dif_pos hz, pi1Set_kpair, if_pos rfl, pi2Set_kpair]

private lemma integerSuccSet_one_zero (hZFC : ModelsZFC M mem) :
    integerSuccSet hZFC (kpairSet hZFC (numeralSet hZFC 1) (numeralSet hZFC 0)) =
      integerZeroSet hZFC := by
  classical
  have hz : mem (kpairSet hZFC (numeralSet hZFC 1) (numeralSet hZFC 0)) (integersSet hZFC) :=
    (mem_integersSet_iff hZFC _).mpr ⟨numeralSet hZFC 0, numeralSet_mem_ω hZFC 0, Or.inr rfl⟩
  have h10 : numeralSet hZFC 1 ≠ numeralSet hZFC 0 := fun h => by
    have := numeralSet_inj hZFC h; omega
  unfold integerSuccSet
  rw [dif_pos hz, pi1Set_kpair, if_neg h10, pi2Set_kpair, dif_pos rfl]

private lemma integerSuccSet_one_succ (hZFC : ModelsZFC M mem) {u : M} (hu : mem u (ωSet hZFC)) :
    integerSuccSet hZFC (kpairSet hZFC (numeralSet hZFC 1) (succSet hZFC u)) =
      kpairSet hZFC (numeralSet hZFC 1) u := by
  classical
  have hz : mem (kpairSet hZFC (numeralSet hZFC 1) (succSet hZFC u)) (integersSet hZFC) :=
    (mem_integersSet_iff hZFC _).mpr ⟨succSet hZFC u, succSet_mem_ω hZFC hu, Or.inr rfl⟩
  have h10 : numeralSet hZFC 1 ≠ numeralSet hZFC 0 := fun h => by
    have := numeralSet_inj hZFC h; omega
  have hs0 : succSet hZFC u ≠ numeralSet hZFC 0 := succSet_ne_emptySet hZFC u
  have hex : ∃ w, mem w (ωSet hZFC) ∧ pi2Set hZFC (kpairSet hZFC (numeralSet hZFC 1) (succSet hZFC u)) =
      succSet hZFC w := ⟨u, hu, pi2Set_kpair hZFC _ _⟩
  unfold integerSuccSet
  rw [dif_pos hz, pi1Set_kpair, if_neg h10, dif_neg (by rw [pi2Set_kpair]; exact hs0), dif_pos hex]
  have hspec : succSet hZFC u = succSet hZFC hex.choose :=
    (pi2Set_kpair hZFC _ _).symm.trans hex.choose_spec.2
  rw [succSet_inj hZFC hspec.symm]

private lemma integerSuccSet_mem (hZFC : ModelsZFC M mem) (z : M) :
    mem (integerSuccSet hZFC z) (integersSet hZFC) := by
  by_cases hz : mem z (integersSet hZFC)
  · obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff hZFC z).mp hz
    · rw [integerSuccSet_zero hZFC hk]
      exact (mem_integersSet_iff hZFC _).mpr ⟨succSet hZFC k, succSet_mem_ω hZFC hk, Or.inl rfl⟩
    · rcases ω_zero_or_succ hZFC hk with rfl | ⟨u, hu, rfl⟩
      · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC]
        exact integerZeroSet_mem hZFC
      · rw [integerSuccSet_one_succ hZFC hu]
        exact (mem_integersSet_iff hZFC _).mpr ⟨u, hu, Or.inr rfl⟩
  · classical
    unfold integerSuccSet
    rw [dif_neg hz]
    exact integerZeroSet_mem hZFC

private lemma eval_integerSucc_dfn (hZFC : ModelsZFC M mem) (z' z : M) :
    evalForm Eq mem ![z', z] Empty.elim integerSucc.dfn ↔ z' = integerSuccSet hZFC z := by
  unfold integerSucc.dfn
  -- Helper for evaluating subexpressions in `b = ![z', z]`
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hnum : ∀ (m : ℕ) {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral m).nestFormulaeFunc ![]) ↔
      x = numeralSet hZFC m := fun m {_} b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (numeral m) _ ![]]
    · exact eval_numeral hZFC m x
    · intro j; exact j.elim0
  have hiz : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integerZero.nestFormulaeFunc ![]) ↔
      x = integerZeroSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integerZero _ ![]]
    · exact eval_integerZero hZFC x
    · intro j; exact j.elim0
  have hω : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (isω.nestFormulaeFunc ![]) ↔
      x = ωSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim isω _ ![]]
    · exact eval_isω hZFC x
    · intro j; exact j.elim0
  have hpi1 : ∀ {k} (b : Fin k → M) (j : Fin k) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₁.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi1Set hZFC (b j) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₁.dfn _ ![b j]]
    · exact eval_pi1_dfn hZFC x (b j)
    · intro l a; fin_cases l; exact evalForm_op_eq mem _ _ _ _
  have hpi2 : ∀ {k} (b : Fin k → M) (j : Fin k) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi2Set hZFC (b j) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₂.dfn _ ![b j]]
    · exact eval_pi2_dfn hZFC x (b j)
    · intro l a; fin_cases l; exact evalForm_op_eq mem _ _ _ _
  -- Evaluate the two branches of `integerSucc.dfn`
  trans ((mem z (integersSet hZFC) ∧
      ((pi1Set hZFC z = numeralSet hZFC 0 ∧
        z' = kpairSet hZFC (numeralSet hZFC 0) (succSet hZFC (pi2Set hZFC z))) ∨
       (pi1Set hZFC z = numeralSet hZFC 1 ∧
        ((pi2Set hZFC z = numeralSet hZFC 0 ∧ z' = integerZeroSet hZFC) ∨
         ∃ n, mem n (ωSet hZFC) ∧ pi2Set hZFC z = succSet hZFC n ∧
           z' = kpairSet hZFC (numeralSet hZFC 1) n)))) ∨
      (¬ mem z (integersSet hZFC) ∧ z' = integerZeroSet hZFC))
  · refine or_congr ?_ ?_
    · refine and_congr ?_ (or_congr (and_congr ?_ ?_) (and_congr ?_ (or_congr (and_congr ?_ ?_) ?_)))
      · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ (pi1Set hZFC z) (numeralSet hZFC 0)
          (fun x => hpi1 ![z', z] 1 x) (fun x => hnum 0 _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ z'
          (kpairSet hZFC (numeralSet hZFC 0) (succSet hZFC (pi2Set hZFC z)))
          (fun _ => evalForm_op_eq mem _ _ _ _)
          (fun k => by
            rw [evalForm_nestFormulaeFunc_unique mem k (z' :> ![z', z]) Empty.elim kpair.dfn _
              ![numeralSet hZFC 0, succSet hZFC (pi2Set hZFC z)]]
            · exact eval_kpair_dfn hZFC k _ _
            · intro i a; fin_cases i
              · exact hnum 0 (z' :> ![z', z]) a
              · change evalForm Eq mem (a :> z' :> ![z', z]) Empty.elim
                  (succ.dfn.nestFormulaeFunc ![kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #3”]]) ↔ _
                rw [evalForm_nestFormulaeFunc_unique mem a (z' :> ![z', z]) Empty.elim succ.dfn _ ![pi2Set hZFC z]]
                · exact eval_succ_dfn hZFC a _
                · intro l c; fin_cases l; exact hpi2 (z' :> ![z', z]) 2 c)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ (pi1Set hZFC z) (numeralSet hZFC 1)
          (fun x => hpi1 ![z', z] 1 x) (fun x => hnum 1 _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ (pi2Set hZFC z) (numeralSet hZFC 0)
          (fun x => hpi2 ![z', z] 1 x) (fun x => hnum 0 _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ z' (integerZeroSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hiz _ x)
      · rw [evalForm_faf_bexs mem ![z', z] Empty.elim _ _ (ωSet hZFC) (fun x => hω _ x)]
        apply exists_congr; intro n
        apply and_congr_right; intro _
        refine and_congr ?_ ?_
        · exact evalForm_faf_eq mem (n :> ωSet hZFC :> ![z', z]) Empty.elim _ _ (pi2Set hZFC z) (succSet hZFC n)
            (fun x => hpi2 (n :> ωSet hZFC :> ![z', z]) 3 x)
            (fun x => by
              rw [evalForm_nestFormulaeFunc_unique mem x (pi2Set hZFC z :> n :> ωSet hZFC :> ![z', z])
                Empty.elim succ.dfn _ ![n]]
              · exact eval_succ_dfn hZFC x n
              · intro l c; fin_cases l; exact evalForm_op_eq mem _ _ _ _)
        · exact evalForm_faf_eq mem (n :> ωSet hZFC :> ![z', z]) Empty.elim _ _ z'
            (kpairSet hZFC (numeralSet hZFC 1) n)
            (fun _ => evalForm_op_eq mem _ _ _ _)
            (fun k => by
              rw [evalForm_nestFormulaeFunc_unique mem k (z' :> n :> ωSet hZFC :> ![z', z]) Empty.elim kpair.dfn _
                ![numeralSet hZFC 1, n]]
              · exact eval_kpair_dfn hZFC k _ _
              · intro i a; fin_cases i
                · exact hnum 1 (z' :> n :> ωSet hZFC :> ![z', z]) a
                · exact evalForm_op_eq mem _ _ _ _)
    · refine and_congr ?_ ?_
      · exact evalForm_faf_not_mem mem ![z', z] Empty.elim _ _ z (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ z' (integerZeroSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hiz _ x)
  · by_cases hz : mem z (integersSet hZFC)
    · simp only [hz, true_and, not_true_eq_false, false_and, or_false]
      obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff hZFC z).mp hz
      · rw [pi1Set_kpair, pi2Set_kpair, integerSuccSet_zero hZFC hk]
        have h01 : numeralSet hZFC 0 ≠ numeralSet hZFC 1 := fun h => by
          have := numeralSet_inj hZFC h; omega
        simp [h01]
      · rw [pi1Set_kpair, pi2Set_kpair]
        have h10 : numeralSet hZFC 1 ≠ numeralSet hZFC 0 := fun h => by
          have := numeralSet_inj hZFC h; omega
        simp only [h10, false_and, false_or, true_and]
        rcases ω_zero_or_succ hZFC hk with rfl | ⟨u, hu, rfl⟩
        · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC]
          constructor
          · rintro (⟨_, h⟩ | ⟨n, _, h0, _⟩)
            · exact h
            · exact (succSet_ne_emptySet hZFC n h0.symm).elim
          · intro h; exact Or.inl ⟨rfl, h⟩
        · rw [integerSuccSet_one_succ hZFC hu]
          have hs0 : succSet hZFC u ≠ numeralSet hZFC 0 := succSet_ne_emptySet hZFC u
          simp only [hs0, false_and, false_or]
          constructor
          · rintro ⟨n, _, hn, h⟩
            rw [← succSet_inj hZFC hn] at h
            exact h
          · intro h; exact ⟨u, hu, rfl, h⟩
    · classical
      simp only [hz, false_and, not_false_eq_true, true_and, false_or]
      unfold integerSuccSet
      rw [dif_neg hz]

private noncomputable def integerPredSet (hZFC : ModelsZFC M mem) (z : M) : M := by
  classical
  exact if hz : mem z (integersSet hZFC) then
    if pi1Set hZFC z = numeralSet hZFC 1 then
      kpairSet hZFC (numeralSet hZFC 1) (succSet hZFC (pi2Set hZFC z))
    else if pi2Set hZFC z = numeralSet hZFC 0 then
      kpairSet hZFC (numeralSet hZFC 1) (numeralSet hZFC 0)
    else if hu : ∃ u, mem u (ωSet hZFC) ∧ pi2Set hZFC z = succSet hZFC u then
      kpairSet hZFC (numeralSet hZFC 0) hu.choose
    else integerZeroSet hZFC
  else integerZeroSet hZFC

private lemma integerPredSet_mem (hZFC : ModelsZFC M mem) (z : M) :
    mem (integerPredSet hZFC z) (integersSet hZFC) := by
  classical
  by_cases hz : mem z (integersSet hZFC)
  · obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff hZFC z).mp hz
    · have h01 : numeralSet hZFC 0 ≠ numeralSet hZFC 1 := fun h => by
        have := numeralSet_inj hZFC h; omega
      unfold integerPredSet
      rw [dif_pos hz, pi1Set_kpair, if_neg h01, pi2Set_kpair]
      rcases ω_zero_or_succ hZFC hk with rfl | ⟨u, hu, rfl⟩
      · have h0 : emptySet hZFC = numeralSet hZFC 0 := rfl
        rw [if_pos h0]
        exact (mem_integersSet_iff hZFC _).mpr ⟨numeralSet hZFC 0, numeralSet_mem_ω hZFC 0, Or.inr rfl⟩
      · have hex : ∃ w, mem w (ωSet hZFC) ∧ succSet hZFC u = succSet hZFC w := ⟨u, hu, rfl⟩
        have hs0 : succSet hZFC u ≠ numeralSet hZFC 0 := succSet_ne_emptySet hZFC u
        rw [if_neg hs0, dif_pos hex]
        exact (mem_integersSet_iff hZFC _).mpr ⟨hex.choose, hex.choose_spec.1, Or.inl rfl⟩
    · unfold integerPredSet
      rw [dif_pos hz, pi1Set_kpair, if_pos rfl, pi2Set_kpair]
      exact (mem_integersSet_iff hZFC _).mpr ⟨succSet hZFC k, succSet_mem_ω hZFC hk, Or.inr rfl⟩
  · unfold integerPredSet
    rw [dif_neg hz]
    exact integerZeroSet_mem hZFC

private lemma integerSuccSet_integerPredSet (hZFC : ModelsZFC M mem) {z : M}
    (hz : mem z (integersSet hZFC)) :
    integerSuccSet hZFC (integerPredSet hZFC z) = z := by
  classical
  obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff hZFC z).mp hz
  · have h01 : numeralSet hZFC 0 ≠ numeralSet hZFC 1 := fun h => by
      have := numeralSet_inj hZFC h; omega
    unfold integerPredSet
    rw [dif_pos hz, pi1Set_kpair, if_neg h01, pi2Set_kpair]
    rcases ω_zero_or_succ hZFC hk with rfl | ⟨u, hu, rfl⟩
    · have h0 : emptySet hZFC = numeralSet hZFC 0 := rfl
      rw [if_pos h0]
      exact integerSuccSet_one_zero hZFC
    · have hex : ∃ w, mem w (ωSet hZFC) ∧ succSet hZFC u = succSet hZFC w := ⟨u, hu, rfl⟩
      have hs0 : succSet hZFC u ≠ numeralSet hZFC 0 := succSet_ne_emptySet hZFC u
      rw [if_neg hs0, dif_pos hex]
      rw [integerSuccSet_zero hZFC hex.choose_spec.1, ← hex.choose_spec.2]
  · unfold integerPredSet
    rw [dif_pos hz, pi1Set_kpair, if_pos rfl, pi2Set_kpair]
    exact integerSuccSet_one_succ hZFC hk

private lemma integerSuccSet_inj (hZFC : ModelsZFC M mem) {a b : M}
    (ha : mem a (integersSet hZFC)) (hb : mem b (integersSet hZFC))
    (hab : integerSuccSet hZFC a = integerSuccSet hZFC b) : a = b := by
  have h10 : numeralSet hZFC 1 ≠ numeralSet hZFC 0 := fun h => by
    have := numeralSet_inj hZFC h; omega
  obtain ⟨ka, hka, rfl | rfl⟩ := (mem_integersSet_iff hZFC a).mp ha <;>
  obtain ⟨kb, hkb, rfl | rfl⟩ := (mem_integersSet_iff hZFC b).mp hb
  · rw [integerSuccSet_zero hZFC hka, integerSuccSet_zero hZFC hkb] at hab
    rw [succSet_inj hZFC (kpairSet_inj hZFC hab).2]
  · rw [integerSuccSet_zero hZFC hka] at hab
    rcases ω_zero_or_succ hZFC hkb with rfl | ⟨u, hu, rfl⟩
    · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC] at hab
      exact (succSet_ne_emptySet hZFC ka (kpairSet_inj hZFC hab).2).elim
    · rw [integerSuccSet_one_succ hZFC hu] at hab
      exact (h10 (kpairSet_inj hZFC hab).1.symm).elim
  · rw [integerSuccSet_zero hZFC hkb] at hab
    rcases ω_zero_or_succ hZFC hka with rfl | ⟨u, hu, rfl⟩
    · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC] at hab
      exact (succSet_ne_emptySet hZFC kb (kpairSet_inj hZFC hab).2.symm).elim
    · rw [integerSuccSet_one_succ hZFC hu] at hab
      exact (h10 (kpairSet_inj hZFC hab).1).elim
  · rcases ω_zero_or_succ hZFC hka with rfl | ⟨ua, hua, rfl⟩ <;>
    rcases ω_zero_or_succ hZFC hkb with rfl | ⟨ub, hub, rfl⟩
    · rfl
    · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC,
        integerSuccSet_one_succ hZFC hub] at hab
      exact (h10 (kpairSet_inj hZFC hab).1.symm).elim
    · rw [show emptySet hZFC = numeralSet hZFC 0 from rfl, integerSuccSet_one_zero hZFC,
        integerSuccSet_one_succ hZFC hua] at hab
      exact (h10 (kpairSet_inj hZFC hab).1).elim
    · rw [integerSuccSet_one_succ hZFC hua, integerSuccSet_one_succ hZFC hub] at hab
      rw [(kpairSet_inj hZFC hab).2]

private lemma eval_integerPred_dfn (hZFC : ModelsZFC M mem) (z' z : M) :
    evalForm Eq mem ![z', z] Empty.elim integerPred.dfn ↔ z' = integerPredSet hZFC z := by
  unfold integerPred.dfn
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hiz : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integerZero.nestFormulaeFunc ![]) ↔
      x = integerZeroSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integerZero _ ![]]
    · exact eval_integerZero hZFC x
    · intro j; exact j.elim0
  trans ((mem z (integersSet hZFC) ∧ mem z' (integersSet hZFC) ∧ z = integerSuccSet hZFC z') ∨
      (¬ mem z (integersSet hZFC) ∧ z' = integerZeroSet hZFC))
  · refine or_congr ?_ ?_
    · refine and_congr ?_ (and_congr ?_ ?_)
      · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z' (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · rw [evalForm_nestFormulae_unique mem ![z', z] Empty.elim integerSucc.dfn _ ![z, z']]
        · exact eval_integerSucc_dfn hZFC z z'
        · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _
    · refine and_congr ?_ ?_
      · exact evalForm_faf_not_mem mem ![z', z] Empty.elim _ _ z (integersSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalForm_faf_eq mem ![z', z] Empty.elim _ _ z' (integerZeroSet hZFC)
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hiz _ x)
  · by_cases hz : mem z (integersSet hZFC)
    · simp only [hz, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨hz', heq⟩
        exact integerSuccSet_inj hZFC hz' (integerPredSet_mem hZFC z)
          (heq.symm.trans (integerSuccSet_integerPredSet hZFC hz).symm)
      · rintro rfl
        exact ⟨integerPredSet_mem hZFC z, (integerSuccSet_integerPredSet hZFC hz).symm⟩
    · classical
      simp only [hz, false_and, not_false_eq_true, true_and, false_or]
      unfold integerPredSet
      rw [dif_neg hz]

-- Finite sets and `instructionTable`
private lemma eval_setPair (hZFC : ModelsZFC M mem)
    {φ ψ : SetTheorySemisentence 1} {a b : M}
    (hφ : ∀ x, evalForm Eq mem ![x] Empty.elim φ ↔ x = a)
    (hψ : ∀ x, evalForm Eq mem ![x] Empty.elim ψ ↔ x = b)
    (x : M) :
    evalForm Eq mem ![x] Empty.elim (setPair φ ψ) ↔ x = kpairSet hZFC a b := by
  unfold setPair
  rw [evalForm_nestFormulaeFunc_unique mem x ![] Empty.elim kpair.dfn _ ![a, b]]
  · exact eval_kpair_dfn hZFC x a b
  · intro i y; fin_cases i
    · exact hφ y
    · exact hψ y

private lemma eval_setTriple (hZFC : ModelsZFC M mem)
    {φ ψ χ : SetTheorySemisentence 1} {a b c : M}
    (hφ : ∀ x, evalForm Eq mem ![x] Empty.elim φ ↔ x = a)
    (hψ : ∀ x, evalForm Eq mem ![x] Empty.elim ψ ↔ x = b)
    (hχ : ∀ x, evalForm Eq mem ![x] Empty.elim χ ↔ x = c)
    (x : M) :
    evalForm Eq mem ![x] Empty.elim (setTriple φ ψ χ) ↔
      x = kpairSet hZFC a (kpairSet hZFC b c) :=
  eval_setPair hZFC hφ (eval_setPair hZFC hψ hχ) x

private noncomputable def finiteSetVal (hZFC : ModelsZFC M mem) : List M → M
  | [] => emptySet hZFC
  | a :: l => insertSet hZFC a (finiteSetVal hZFC l)

private lemma mem_finiteSetVal (hZFC : ModelsZFC M mem) :
    ∀ (l : List M) (z : M), mem z (finiteSetVal hZFC l) ↔ z ∈ l
  | [], z => by simp [finiteSetVal, not_mem_emptySet hZFC]
  | a :: l, z => by
    simp only [finiteSetVal, mem_insertSet hZFC, List.mem_cons, mem_finiteSetVal hZFC l]

private lemma eval_finiteSet (hZFC : ModelsZFC M mem) :
    ∀ (L : List (SetTheorySemisentence 1)) (vals : List M),
      List.Forall₂ (fun φ a => ∀ x, evalForm Eq mem ![x] Empty.elim φ ↔ x = a) L vals →
      ∀ x, evalForm Eq mem ![x] Empty.elim (finiteSet L) ↔ x = finiteSetVal hZFC vals
  | [], [], _, x => eq_emptySet_iff hZFC x
  | φ :: L, a :: vals, h, x => by
    cases h with
    | cons ha hL =>
      unfold finiteSet
      rw [evalForm_nestFormulaeFunc_unique mem x ![] Empty.elim insert.dfn _
        ![a, finiteSetVal hZFC vals]]
      · exact eval_insert_dfn hZFC x a (finiteSetVal hZFC vals)
      · intro i y; fin_cases i
        · exact ha y
        · exact eval_finiteSet hZFC L vals hL y

private noncomputable def transitionEntryVal (hZFC : ModelsZFC M mem)
    (q sym q' w d : ℕ) : M :=
  kpairSet hZFC (kpairSet hZFC (numeralSet hZFC q) (numeralSet hZFC sym))
    (kpairSet hZFC (numeralSet hZFC q')
      (kpairSet hZFC (numeralSet hZFC w) (numeralSet hZFC d)))

private lemma eval_transitionEntry (hZFC : ModelsZFC M mem) (q sym q' w d : ℕ) (x : M) :
    evalForm Eq mem ![x] Empty.elim (transitionEntry q sym q' w d) ↔
      x = transitionEntryVal hZFC q sym q' w d :=
  eval_setPair hZFC
    (eval_setPair hZFC (eval_numeral hZFC q) (eval_numeral hZFC sym))
    (eval_setTriple hZFC (eval_numeral hZFC q') (eval_numeral hZFC w) (eval_numeral hZFC d)) x

private noncomputable def transitionEntryVals (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : List M :=
  (List.ofFn fun q : Fin n =>
    List.ofFn fun sym : Fin 2 =>
      let out := transitionCode M_tm q sym
      transitionEntryVal hZFC q.val sym.val out.1 out.2.1 out.2.2).flatten ++
  List.ofFn fun sym : Fin 2 =>
    transitionEntryVal hZFC n sym.val n sym.val (directionCode none)

private noncomputable def instructionTableSet (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : M :=
  finiteSetVal hZFC (transitionEntryVals hZFC M_tm)

private lemma eval_instructionTable (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (x : M) :
    evalForm Eq mem ![x] Empty.elim (instructionTable M_tm) ↔
      x = instructionTableSet hZFC M_tm := by
  unfold instructionTable instructionTableSet
  apply eval_finiteSet hZFC
  unfold transitionEntries transitionEntryVals
  have hApp : ∀ {α β} {R : α → β → Prop} {l₁ l₂ r₁ r₂},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) :=
    fun h1 h2 => by induction h1 with | nil => exact h2 | cons ha _ ih => exact .cons ha ih
  have hFlat : ∀ {α β} {R : α → β → Prop} {ll₁ ll₂},
      List.Forall₂ (List.Forall₂ R) ll₁ ll₂ → List.Forall₂ R ll₁.flatten ll₂.flatten :=
    fun h => by induction h with | nil => exact .nil | cons ha _ ih => exact hApp ha ih
  apply hApp
  · apply hFlat
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i hi₁ hi₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j hj₁ hj₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact eval_transitionEntry hZFC _ _ _ _ _
  · rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j hj₁ hj₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact eval_transitionEntry hZFC _ _ _ _ _

private lemma transitionCode_bounds {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n))
    (q : Fin n) (s : Fin 2) :
    (transitionCode M_tm q s).1 < n + 1 ∧
    (transitionCode M_tm q s).2.1 < 2 ∧
    (transitionCode M_tm q s).2.2 < 3 := by
  unfold transitionCode
  cases M_tm q s with
  | none => exact ⟨Nat.lt_succ_self n, s.isLt, by simp [directionCode]⟩
  | some p =>
    rcases p with ⟨q', ⟨sym, dir⟩⟩
    refine ⟨?_, sym.isLt, ?_⟩
    · cases q' with
      | none => exact Nat.lt_succ_self n
      | some r => exact Nat.lt_succ_of_lt r.isLt
    · cases dir <;> simp [directionCode]

private lemma valueSet_instructionTable (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n))
    {q s : ℕ} (hq : q < n + 1) (hs : s < 2) :
    ∃ q' < n + 1, ∃ w < 2, ∃ d < 3,
      valueSet hZFC (instructionTableSet hZFC M_tm)
        (kpairSet hZFC (numeralSet hZFC q) (numeralSet hZFC s)) =
      kpairSet hZFC (numeralSet hZFC q')
        (kpairSet hZFC (numeralSet hZFC w) (numeralSet hZFC d)) := by
  have hmem_iff : ∀ k, mem k (instructionTableSet hZFC M_tm) ↔
      (∃ (q₁ : Fin n) (s₁ : Fin 2),
        let out := transitionCode M_tm q₁ s₁
        k = transitionEntryVal hZFC q₁.val s₁.val out.1 out.2.1 out.2.2) ∨
      (∃ s₁ : Fin 2, k = transitionEntryVal hZFC n s₁.val n s₁.val (directionCode none)) := by
    intro k
    unfold instructionTableSet transitionEntryVals
    rw [mem_finiteSetVal hZFC, List.mem_append, List.mem_flatten]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨l, hl, hkl⟩
        obtain ⟨q₁, rfl⟩ := List.mem_ofFn.mp hl
        obtain ⟨s₁, rfl⟩ := List.mem_ofFn.mp hkl
        exact ⟨q₁, s₁, rfl⟩
      · rintro ⟨q₁, s₁, rfl⟩
        exact ⟨_, List.mem_ofFn.mpr ⟨q₁, rfl⟩, List.mem_ofFn.mpr ⟨s₁, rfl⟩⟩
    · simp only [List.mem_ofFn, eq_comm]
  by_cases hqn : q < n
  · let qf : Fin n := ⟨q, hqn⟩
    let sf : Fin 2 := ⟨s, hs⟩
    let out := transitionCode M_tm qf sf
    obtain ⟨hq', hw, hd⟩ := transitionCode_bounds M_tm qf sf
    refine ⟨out.1, hq', out.2.1, hw, out.2.2, hd, ?_⟩
    apply valueSet_eq_of_unique hZFC
    · exact (hmem_iff _).mpr (Or.inl ⟨qf, sf, rfl⟩)
    · intro y' hy'
      rcases (hmem_iff _).mp hy' with ⟨q₁, s₁, heq⟩ | ⟨s₁, heq⟩
      · have ⟨hl, hr⟩ := kpairSet_inj hZFC heq
        have ⟨hq1, hs1⟩ := kpairSet_inj hZFC hl
        have hqeq : q₁ = qf := Fin.ext (numeralSet_inj hZFC hq1).symm
        have hseq : s₁ = sf := Fin.ext (numeralSet_inj hZFC hs1).symm
        subst hqeq; subst hseq
        exact hr
      · have ⟨hl, _⟩ := kpairSet_inj hZFC heq
        have ⟨hq1, _⟩ := kpairSet_inj hZFC hl
        have := numeralSet_inj hZFC hq1
        omega
  · have hqeq : q = n := by omega
    subst q
    let sf : Fin 2 := ⟨s, hs⟩
    refine ⟨n, Nat.lt_succ_self n, s, hs, directionCode none, by decide, ?_⟩
    apply valueSet_eq_of_unique hZFC
    · exact (hmem_iff _).mpr (Or.inr ⟨sf, rfl⟩)
    · intro y' hy'
      rcases (hmem_iff _).mp hy' with ⟨q₁, s₁, heq⟩ | ⟨s₁, heq⟩
      · have ⟨hl, _⟩ := kpairSet_inj hZFC heq
        have ⟨hq1, _⟩ := kpairSet_inj hZFC hl
        have := numeralSet_inj hZFC hq1
        omega
      · have ⟨hl, hr⟩ := kpairSet_inj hZFC heq
        have ⟨_, hs1⟩ := kpairSet_inj hZFC hl
        have hseq : s₁ = sf := Fin.ext (numeralSet_inj hZFC hs1).symm
        subst hseq
        exact hr

-- Empty tape, initial configuration, and tape update
private lemma exists_emptyTapeSet (hZFC : ModelsZFC M mem) :
    ∃ f : M, IsFuncModel hZFC f (integersSet hZFC) (numeralSet hZFC 2) ∧
      ∀ i, mem i (integersSet hZFC) → valueSet hZFC f i = numeralSet hZFC 0 := by
  let φ : SetTheorySemiproposition 1 :=
    “p. ∃ i ∈ &0, !(Rewriting.emb kpair.dfn) p i &1”
  let e : ℕ → M := fun k => if k = 0 then integersSet hZFC else numeralSet hZFC 0
  obtain ⟨f, hf⟩ := zfc_sep hZFC φ e (prodSet hZFC (integersSet hZFC) (numeralSet hZFC 2))
  have hmem : ∀ p, mem p f ↔ ∃ i, mem i (integersSet hZFC) ∧ p = kpairSet hZFC i (numeralSet hZFC 0) := by
    intro p
    refine (hf p).trans ?_
    have hφ : evalForm Eq mem ![p] e φ ↔
        ∃ i, mem i (integersSet hZFC) ∧ p = kpairSet hZFC i (numeralSet hZFC 0) := by
      dsimp only [φ]
      rw [evalForm_bexsMem]
      apply exists_congr; intro i
      apply and_congr_right; intro _
      rw [evalForm_subst, evalForm_emb]
      have hb : (fun j : Fin 3 => evalTerm (i :> ![p]) e
          (((#1 : Semiterm ℒₛₑₜ ℕ 2) :> #0 :> &1 :> ![]) j)) = ![p, i, numeralSet hZFC 0] := by
        funext j; fin_cases j <;> rfl
      rw [hb]
      exact eval_kpair_dfn hZFC p i (numeralSet hZFC 0)
    rw [hφ]
    constructor
    · exact And.right
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(mem_prodSet hZFC _ _ _).mpr ⟨i, hi, numeralSet hZFC 0,
        (mem_numeralSet_iff hZFC 2 _).mpr ⟨0, by omega, rfl⟩, rfl⟩, i, hi, rfl⟩
  have hfunc : IsFuncModel hZFC f (integersSet hZFC) (numeralSet hZFC 2) := by
    refine ⟨fun p hp => ((hf p).mp hp).1, fun i hi => ?_⟩
    refine ⟨numeralSet hZFC 0, (hmem _).mpr ⟨i, hi, rfl⟩, fun y hy => ?_⟩
    obtain ⟨j, _, heq⟩ := (hmem _).mp hy
    exact (kpairSet_inj hZFC heq).2
  refine ⟨f, hfunc, fun i hi => valueSet_eq_of_unique hZFC ((hmem _).mpr ⟨i, hi, rfl⟩) fun y hy => ?_⟩
  obtain ⟨j, _, heq⟩ := (hmem _).mp hy
  exact (kpairSet_inj hZFC heq).2

private noncomputable def emptyTapeSet (hZFC : ModelsZFC M mem) : M :=
  (exists_emptyTapeSet hZFC).choose

private lemma emptyTapeSet_spec (hZFC : ModelsZFC M mem) :
    IsFuncModel hZFC (emptyTapeSet hZFC) (integersSet hZFC) (numeralSet hZFC 2) ∧
      ∀ i, mem i (integersSet hZFC) → valueSet hZFC (emptyTapeSet hZFC) i = numeralSet hZFC 0 :=
  (exists_emptyTapeSet hZFC).choose_spec

private lemma func_ext (hZFC : ModelsZFC M mem) {X Y f g : M}
    (hf : IsFuncModel hZFC f X Y) (hg : IsFuncModel hZFC g X Y)
    (heq : ∀ x, mem x X → valueSet hZFC f x = valueSet hZFC g x) : f = g := by
  apply zfc_ext hZFC
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodSet hZFC X Y p).mp (hf.1 p hp)
    obtain ⟨y₀, hy₀, huniq⟩ := hf.2 x hx
    have hyv : valueSet hZFC f x = y := by
      rw [valueSet_eq_of_unique hZFC hy₀ huniq, huniq y hp]
    rw [heq x hx] at hyv
    rw [← hyv]
    exact (valueSet_mem_codomain hZFC hg hx).2
  · intro hp
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodSet hZFC X Y p).mp (hg.1 p hp)
    obtain ⟨y₀, hy₀, huniq⟩ := hg.2 x hx
    have hyv : valueSet hZFC g x = y := by
      rw [valueSet_eq_of_unique hZFC hy₀ huniq, huniq y hp]
    rw [← heq x hx] at hyv
    rw [← hyv]
    exact (valueSet_mem_codomain hZFC hf hx).2

private lemma eval_emptyTape (hZFC : ModelsZFC M mem) (f : M) :
    evalForm Eq mem ![f] Empty.elim emptyTape ↔ f = emptyTapeSet hZFC := by
  unfold emptyTape
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hnum : ∀ (m : ℕ) {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral m).nestFormulaeFunc ![]) ↔
      x = numeralSet hZFC m := fun m {_} b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (numeral m) _ ![]]
    · exact eval_numeral hZFC m x
    · intro j; exact j.elim0
  trans (IsFuncModel hZFC f (integersSet hZFC) (numeralSet hZFC 2) ∧
      ∀ i, mem i (integersSet hZFC) → valueSet hZFC f i = numeralSet hZFC 0)
  · refine and_congr ?_ ?_
    · refine (evalForm_faf_mem mem ![f] Empty.elim _ _ f
        (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC))
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun F => by
          rw [evalForm_nestFormulaeFunc_unique mem F (f :> ![f]) Empty.elim function.dfn _
            ![numeralSet hZFC 2, integersSet hZFC]]
          · exact eval_function_dfn hZFC F _ _
          · intro j b; fin_cases j
            · exact hnum 2 (f :> ![f]) b
            · exact hZ (f :> ![f]) b)).trans (mem_functionSet hZFC _ _ f)
    · rw [evalForm_faf_ball mem ![f] Empty.elim _ _ (integersSet hZFC) (fun x => hZ _ x)]
      apply forall_congr'; intro i
      apply imp_congr Iff.rfl
      exact evalForm_faf_eq mem (i :> integersSet hZFC :> ![f]) Empty.elim _ _
        (valueSet hZFC f i) (numeralSet hZFC 0)
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v (i :> integersSet hZFC :> ![f]) Empty.elim value.dfn _ ![f, i]]
          · exact eval_value_dfn hZFC v f i
          · intro j b; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
        (fun x => hnum 0 _ x)
  · constructor
    · rintro ⟨hf, hval⟩
      exact func_ext hZFC hf (emptyTapeSet_spec hZFC).1 fun i hi => by
        rw [hval i hi, (emptyTapeSet_spec hZFC).2 i hi]
    · rintro rfl
      exact emptyTapeSet_spec hZFC

private noncomputable def initialConfigSet (hZFC : ModelsZFC M mem) : M :=
  kpairSet hZFC (numeralSet hZFC 0) (kpairSet hZFC (integerZeroSet hZFC) (emptyTapeSet hZFC))

private lemma initialConfigSet_mem (hZFC : ModelsZFC M mem) (n : ℕ) [NeZero n] :
    mem (initialConfigSet hZFC) (configSetVal hZFC (n + 1)) := by
  unfold initialConfigSet configSetVal
  rw [mem_prodSet hZFC]
  refine ⟨numeralSet hZFC 0, (mem_numeralSet_iff hZFC (n + 1) _).mpr ⟨0, Nat.succ_pos n, rfl⟩,
    kpairSet hZFC (integerZeroSet hZFC) (emptyTapeSet hZFC), ?_, rfl⟩
  rw [mem_prodSet hZFC]
  exact ⟨integerZeroSet hZFC, integerZeroSet_mem hZFC, emptyTapeSet hZFC,
    (mem_functionSet hZFC _ _ _).mpr (emptyTapeSet_spec hZFC).1, rfl⟩

private lemma eval_initialConfig (hZFC : ModelsZFC M mem) (z : M) :
    evalForm Eq mem ![z] Empty.elim initialConfig ↔ z = initialConfigSet hZFC := by
  unfold initialConfig
  exact evalForm_faf_eq mem ![z] Empty.elim _ _ z (initialConfigSet hZFC)
    (fun _ => evalForm_op_eq mem _ _ _ _)
    (fun k => by
      rw [evalForm_nestFormulaeFunc_unique mem k (z :> ![z]) Empty.elim kpair.dfn _
        ![numeralSet hZFC 0, kpairSet hZFC (integerZeroSet hZFC) (emptyTapeSet hZFC)]]
      · exact eval_kpair_dfn hZFC k _ _
      · intro i a; fin_cases i
        · change evalForm Eq mem (a :> z :> ![z]) Empty.elim
            ((numeral 0).nestFormulaeFunc ![]) ↔ a = numeralSet hZFC 0
          rw [evalForm_nestFormulaeFunc_unique mem a (z :> ![z]) Empty.elim (numeral 0) _ ![]]
          · exact eval_numeral hZFC 0 a
          · intro j; exact j.elim0
        · change evalForm Eq mem (a :> z :> ![z]) Empty.elim
            (kpair.dfn.nestFormulaeFunc ![integerZero.nestFormulaeFunc ![], emptyTape.nestFormulaeFunc ![]]) ↔ _
          rw [evalForm_nestFormulaeFunc_unique mem a (z :> ![z]) Empty.elim kpair.dfn _
            ![integerZeroSet hZFC, emptyTapeSet hZFC]]
          · exact eval_kpair_dfn hZFC a _ _
          · intro j b; fin_cases j
            · change evalForm Eq mem (b :> z :> ![z]) Empty.elim
                (integerZero.nestFormulaeFunc ![]) ↔ b = integerZeroSet hZFC
              rw [evalForm_nestFormulaeFunc_unique mem b (z :> ![z]) Empty.elim integerZero _ ![]]
              · exact eval_integerZero hZFC b
              · intro l; exact l.elim0
            · change evalForm Eq mem (b :> z :> ![z]) Empty.elim
                (emptyTape.nestFormulaeFunc ![]) ↔ b = emptyTapeSet hZFC
              rw [evalForm_nestFormulaeFunc_unique mem b (z :> ![z]) Empty.elim emptyTape _ ![]]
              · exact eval_emptyTape hZFC b
              · intro l; exact l.elim0)

private lemma exists_tapeUpdate (hZFC : ModelsZFC M mem) {tape pos w : M}
    (htape : IsFuncModel hZFC tape (integersSet hZFC) (numeralSet hZFC 2))
    (hpos : mem pos (integersSet hZFC)) (hw : mem w (numeralSet hZFC 2)) :
    ∃ tape' : M, IsFuncModel hZFC tape' (integersSet hZFC) (numeralSet hZFC 2) ∧
      valueSet hZFC tape' pos = w ∧
      ∀ k, mem k (integersSet hZFC) → k ≠ pos → valueSet hZFC tape' k = valueSet hZFC tape k := by
  let φ : SetTheorySemiproposition 1 :=
    “p. (p ∈ &0 ∧ ¬ ∃ y, !(Rewriting.emb kpair.dfn) p &1 y) ∨ !(Rewriting.emb kpair.dfn) p &1 &2”
  let e : ℕ → M := fun k => if k = 0 then tape else if k = 1 then pos else w
  obtain ⟨tape', ht'⟩ := zfc_sep hZFC φ e (prodSet hZFC (integersSet hZFC) (numeralSet hZFC 2))
  have hmem : ∀ p, mem p tape' ↔
      (mem p tape ∧ ¬ ∃ y, p = kpairSet hZFC pos y) ∨ p = kpairSet hZFC pos w := by
    intro p
    refine (ht' p).trans ?_
    have hφ : evalForm Eq mem ![p] e φ ↔
        (mem p tape ∧ ¬ ∃ y, p = kpairSet hZFC pos y) ∨ p = kpairSet hZFC pos w := by
      dsimp only [φ]
      refine or_congr (and_congr (evalForm_op_mem mem _ _ _ _) ?_) ?_
      · rw [evalForm_neg]
        apply not_congr
        apply exists_congr; intro y
        rw [evalForm_subst, evalForm_emb]
        have hb : (fun j : Fin 3 => evalTerm (y :> ![p]) e
            (((#1 : Semiterm ℒₛₑₜ ℕ 2) :> &1 :> #0 :> ![]) j)) = ![p, pos, y] := by
          funext j; fin_cases j <;> rfl
        rw [hb]; exact eval_kpair_dfn hZFC p pos y
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun j : Fin 3 => evalTerm ![p] e
            (((#0 : Semiterm ℒₛₑₜ ℕ 1) :> &1 :> &2 :> ![]) j)) = ![p, pos, w] := by
          funext j; fin_cases j <;> rfl
        rw [hb]; exact eval_kpair_dfn hZFC p pos w
    rw [hφ]
    constructor
    · exact And.right
    · rintro (⟨hpt, hno⟩ | rfl)
      · exact ⟨htape.1 p hpt, Or.inl ⟨hpt, hno⟩⟩
      · exact ⟨(mem_prodSet hZFC _ _ _).mpr ⟨pos, hpos, w, hw, rfl⟩, Or.inr rfl⟩
  have hfunc : IsFuncModel hZFC tape' (integersSet hZFC) (numeralSet hZFC 2) := by
    refine ⟨fun p hp => ((ht' p).mp hp).1, fun k hk => ?_⟩
    by_cases hkp : k = pos
    · subst hkp
      refine ⟨w, (hmem _).mpr (Or.inr rfl), fun y hy => ?_⟩
      rcases (hmem _).mp hy with ⟨_, hno⟩ | heq
      · exact (hno ⟨y, rfl⟩).elim
      · exact (kpairSet_inj hZFC heq).2
    · obtain ⟨y, hy, huniq⟩ := htape.2 k hk
      refine ⟨y, (hmem _).mpr (Or.inl ⟨hy, fun ⟨y', heq⟩ => hkp (kpairSet_inj hZFC heq).1⟩), fun z hz => ?_⟩
      rcases (hmem _).mp hz with ⟨hzt, _⟩ | heq
      · exact huniq z hzt
      · exact (hkp (kpairSet_inj hZFC heq).1).elim
  refine ⟨tape', hfunc, ?_, ?_⟩
  · apply valueSet_eq_of_unique hZFC ((hmem _).mpr (Or.inr rfl))
    intro y hy
    rcases (hmem _).mp hy with ⟨_, hno⟩ | heq
    · exact (hno ⟨y, rfl⟩).elim
    · exact (kpairSet_inj hZFC heq).2
  · intro k hk hkp
    obtain ⟨y, hy, huniq⟩ := htape.2 k hk
    have hv1 : valueSet hZFC tape k = y := valueSet_eq_of_unique hZFC hy huniq
    rw [hv1]
    apply valueSet_eq_of_unique hZFC
      ((hmem _).mpr (Or.inl ⟨hy, fun ⟨y', heq⟩ => hkp (kpairSet_inj hZFC heq).1⟩))
    intro z hz
    rcases (hmem _).mp hz with ⟨hzt, _⟩ | heq
    · exact huniq z hzt
    · exact (hkp (kpairSet_inj hZFC heq).1).elim

private lemma eval_nextConfig (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (z' z : M) :
    evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) ↔
      mem z (configSetVal hZFC (n + 1)) ∧ mem z' (configSetVal hZFC (n + 1)) ∧
      let t := valueSet hZFC (instructionTableSet hZFC M_tm)
        (kpairSet hZFC (pi1Set hZFC z) (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) (pi1Set hZFC (pi2Set hZFC z))))
      pi1Set hZFC z' = pi1Set hZFC t ∧
      ((pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 0 ∧
          pi1Set hZFC (pi2Set hZFC z') = integerPredSet hZFC (pi1Set hZFC (pi2Set hZFC z))) ∨
       (pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 1 ∧
          pi1Set hZFC (pi2Set hZFC z') = pi1Set hZFC (pi2Set hZFC z)) ∨
       (pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 2 ∧
          pi1Set hZFC (pi2Set hZFC z') = integerSuccSet hZFC (pi1Set hZFC (pi2Set hZFC z)))) ∧
      valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) (pi1Set hZFC (pi2Set hZFC z)) = pi1Set hZFC (pi2Set hZFC t) ∧
      ∀ k, mem k (integersSet hZFC) → k ≠ pi1Set hZFC (pi2Set hZFC z) →
        valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) k = valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) k := by
  -- Helper lemmas for repeated nested faf terms in arbitrary context `b`
  have hC : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((configSet (n + 1)).nestFormulaeFunc ![]) ↔
      x = configSetVal hZFC (n + 1) := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (configSet (n + 1)) _ ![]]
    · exact eval_configSet hZFC (n + 1) x
    · intro j; exact j.elim0
  have hI : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((instructionTable M_tm).nestFormulaeFunc ![]) ↔
      x = instructionTableSet hZFC M_tm := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (instructionTable M_tm) _ ![]]
    · exact eval_instructionTable hZFC M_tm x
    · intro j; exact j.elim0
  have hZ : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hnum : ∀ (r : ℕ) {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral r).nestFormulaeFunc ![]) ↔
      x = numeralSet hZFC r := fun r {_} b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (numeral r) _ ![]]
    · exact eval_numeral hZFC r x
    · intro j; exact j.elim0
  have hpi1v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₁.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi1Set hZFC (b j) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₁.dfn _ ![b j]]
    · exact eval_pi1_dfn hZFC x (b j)
    · intro l a; fin_cases l; exact evalForm_op_eq mem _ _ _ _
  have hpi2v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi2Set hZFC (b j) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₂.dfn _ ![b j]]
    · exact eval_pi2_dfn hZFC x (b j)
    · intro l a; fin_cases l; exact evalForm_op_eq mem _ _ _ _
  have hpi12v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim
        (kpair.π₁.dfn.nestFormulaeFunc ![kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]]) ↔
        x = pi1Set hZFC (pi2Set hZFC (b j)) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₁.dfn _ ![pi2Set hZFC (b j)]]
    · exact eval_pi1_dfn hZFC x _
    · intro l a; fin_cases l; exact hpi2v b j a
  have hpi22v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim
        (kpair.π₂.dfn.nestFormulaeFunc ![kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]]) ↔
        x = pi2Set hZFC (pi2Set hZFC (b j)) := fun b j x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim kpair.π₂.dfn _ ![pi2Set hZFC (b j)]]
    · exact eval_pi2_dfn hZFC x _
    · intro l a; fin_cases l; exact hpi2v b j a
  unfold nextConfig
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z (configSetVal hZFC (n + 1))
      (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hC _ x)
  · exact evalForm_faf_mem mem ![z', z] Empty.elim _ _ z' (configSetVal hZFC (n + 1))
      (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hC _ x)
  · -- Existential over `t`
    dsimp only
    let t0 := valueSet hZFC (instructionTableSet hZFC M_tm)
      (kpairSet hZFC (pi1Set hZFC z) (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) (pi1Set hZFC (pi2Set hZFC z))))
    trans (∃ t, t = t0 ∧ pi1Set hZFC z' = pi1Set hZFC t ∧
        ((pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 0 ∧
            pi1Set hZFC (pi2Set hZFC z') = integerPredSet hZFC (pi1Set hZFC (pi2Set hZFC z))) ∨
         (pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 1 ∧
            pi1Set hZFC (pi2Set hZFC z') = pi1Set hZFC (pi2Set hZFC z)) ∨
         (pi2Set hZFC (pi2Set hZFC t) = numeralSet hZFC 2 ∧
            pi1Set hZFC (pi2Set hZFC z') = integerSuccSet hZFC (pi1Set hZFC (pi2Set hZFC z)))) ∧
        valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) (pi1Set hZFC (pi2Set hZFC z)) = pi1Set hZFC (pi2Set hZFC t) ∧
        ∀ k, mem k (integersSet hZFC) → k ≠ pi1Set hZFC (pi2Set hZFC z) →
          valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) k = valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) k)
    swap
    · simp only [exists_eq_left]; rfl
    apply exists_congr; intro t
    let b := t :> ![z', z]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · -- `t = t0`
      exact evalForm_faf_eq mem b Empty.elim _ _ t t0
        (fun _ => evalForm_op_eq mem _ _ _ _)
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v (t :> b) Empty.elim value.dfn _
            ![instructionTableSet hZFC M_tm,
              kpairSet hZFC (pi1Set hZFC z)
                (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) (pi1Set hZFC (pi2Set hZFC z)))]]
          · exact eval_value_dfn hZFC v _ _
          · intro i a; fin_cases i
            · exact hI (t :> b) a
            · change evalForm Eq mem (a :> t :> b) Empty.elim
                (kpair.dfn.nestFormulaeFunc ![_, _]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem a (t :> b) Empty.elim kpair.dfn _
                ![pi1Set hZFC z, valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) (pi1Set hZFC (pi2Set hZFC z))]]
              · exact eval_kpair_dfn hZFC a _ _
              · intro j c; fin_cases j
                · exact hpi1v (t :> b) 3 c
                · change evalForm Eq mem (c :> t :> b) Empty.elim
                    (value.dfn.nestFormulaeFunc ![_, _]) ↔ _
                  rw [evalForm_nestFormulaeFunc_unique mem c (t :> b) Empty.elim value.dfn _
                    ![pi2Set hZFC (pi2Set hZFC z), pi1Set hZFC (pi2Set hZFC z)]]
                  · exact eval_value_dfn hZFC c _ _
                  · intro l d; fin_cases l
                    · exact hpi22v (t :> b) 3 d
                    · exact hpi12v (t :> b) 3 d)
    · -- `π₁ z' = π₁ t`
      exact evalForm_faf_eq mem b Empty.elim _ _ (pi1Set hZFC z') (pi1Set hZFC t)
        (fun x => hpi1v b 1 x) (fun x => hpi1v (pi1Set hZFC z' :> b) 1 x)
    · -- direction disjunction
      refine or_congr (and_congr ?_ ?_) (or_congr (and_congr ?_ ?_) (and_congr ?_ ?_))
      · exact evalForm_faf_eq mem b Empty.elim _ _ (pi2Set hZFC (pi2Set hZFC t)) (numeralSet hZFC 0)
          (fun x => hpi22v b 0 x) (fun x => hnum 0 _ x)
      · rw [evalForm_nestFormulae_unique mem b Empty.elim integerPred.dfn _
          ![pi1Set hZFC (pi2Set hZFC z'), pi1Set hZFC (pi2Set hZFC z)]]
        · exact eval_integerPred_dfn hZFC _ _
        · intro i a; fin_cases i
          · exact hpi12v b 1 a
          · exact hpi12v b 2 a
      · exact evalForm_faf_eq mem b Empty.elim _ _ (pi2Set hZFC (pi2Set hZFC t)) (numeralSet hZFC 1)
          (fun x => hpi22v b 0 x) (fun x => hnum 1 _ x)
      · exact evalForm_faf_eq mem b Empty.elim _ _ (pi1Set hZFC (pi2Set hZFC z')) (pi1Set hZFC (pi2Set hZFC z))
          (fun x => hpi12v b 1 x) (fun x => hpi12v (pi1Set hZFC (pi2Set hZFC z') :> b) 3 x)
      · exact evalForm_faf_eq mem b Empty.elim _ _ (pi2Set hZFC (pi2Set hZFC t)) (numeralSet hZFC 2)
          (fun x => hpi22v b 0 x) (fun x => hnum 2 _ x)
      · rw [evalForm_nestFormulae_unique mem b Empty.elim integerSucc.dfn _
          ![pi1Set hZFC (pi2Set hZFC z'), pi1Set hZFC (pi2Set hZFC z)]]
        · exact eval_integerSucc_dfn hZFC _ _
        · intro i a; fin_cases i
          · exact hpi12v b 1 a
          · exact hpi12v b 2 a
    · -- tape at cursor
      exact evalForm_faf_eq mem b Empty.elim _ _
        (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) (pi1Set hZFC (pi2Set hZFC z)))
        (pi1Set hZFC (pi2Set hZFC t))
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v b Empty.elim value.dfn _
            ![pi2Set hZFC (pi2Set hZFC z'), pi1Set hZFC (pi2Set hZFC z)]]
          · exact eval_value_dfn hZFC v _ _
          · intro i a; fin_cases i
            · exact hpi22v b 1 a
            · exact hpi12v b 2 a)
        (fun x => hpi12v (_ :> b) 1 x)
    · -- tape elsewhere
      rw [evalForm_faf_ball mem b Empty.elim _ _ (integersSet hZFC) (fun x => hZ b x)]
      apply forall_congr'; intro k
      apply imp_congr Iff.rfl
      rw [evalForm_imply]
      let b2 := k :> integersSet hZFC :> b
      refine imp_congr ?_ ?_
      · exact evalForm_faf_ne mem b2 Empty.elim _ _ k (pi1Set hZFC (pi2Set hZFC z))
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun x => hpi12v (k :> b2) 5 x)
      · exact evalForm_faf_eq mem b2 Empty.elim _ _
          (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z')) k)
          (valueSet hZFC (pi2Set hZFC (pi2Set hZFC z)) k)
          (fun v => by
            rw [evalForm_nestFormulaeFunc_unique mem v b2 Empty.elim value.dfn _
              ![pi2Set hZFC (pi2Set hZFC z'), k]]
            · exact eval_value_dfn hZFC v _ _
            · intro i a; fin_cases i
              · exact hpi22v b2 3 a
              · exact evalForm_op_eq mem _ _ _ _)
          (fun v => by
            rw [evalForm_nestFormulaeFunc_unique mem v (_ :> b2) Empty.elim value.dfn _
              ![pi2Set hZFC (pi2Set hZFC z), k]]
            · exact eval_value_dfn hZFC v _ _
            · intro i a; fin_cases i
              · exact hpi22v (_ :> b2) 5 a
              · exact evalForm_op_eq mem _ _ _ _)

private lemma nextConfig_existsUnique (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) {z : M}
    (hz : mem z (configSetVal hZFC (n + 1))) :
    ∃! z', mem z' (configSetVal hZFC (n + 1)) ∧
      evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
  obtain ⟨q, hq, rest, hrest, rfl⟩ := (mem_prodSet hZFC _ _ z).mp hz
  obtain ⟨pos, hpos, tape, htapeMem, rfl⟩ := (mem_prodSet hZFC _ _ rest).mp hrest
  have htape : IsFuncModel hZFC tape (integersSet hZFC) (numeralSet hZFC 2) :=
    (mem_functionSet hZFC _ _ tape).mp htapeMem
  obtain ⟨qn, hqn, rfl⟩ := (mem_numeralSet_iff hZFC (n + 1) q).mp hq
  have hsymMem : mem (valueSet hZFC tape pos) (numeralSet hZFC 2) :=
    (valueSet_mem_codomain hZFC htape hpos).1
  obtain ⟨sn, hsn, hsymEq⟩ := (mem_numeralSet_iff hZFC 2 _).mp hsymMem
  obtain ⟨q', hq', w, hw, d, hd, htVal⟩ := valueSet_instructionTable hZFC M_tm hqn hsn
  let pos' : M := if d = 0 then integerPredSet hZFC pos else if d = 1 then pos else integerSuccSet hZFC pos
  have hpos' : mem pos' (integersSet hZFC) := by
    dsimp only [pos']
    split_ifs
    · exact integerPredSet_mem hZFC pos
    · exact hpos
    · exact integerSuccSet_mem hZFC pos
  have hwMem : mem (numeralSet hZFC w) (numeralSet hZFC 2) :=
    (mem_numeralSet_iff hZFC 2 _).mpr ⟨w, hw, rfl⟩
  obtain ⟨tape', htape', ht'pos, ht'other⟩ := exists_tapeUpdate hZFC htape hpos hwMem
  let z0 := kpairSet hZFC (numeralSet hZFC q') (kpairSet hZFC pos' tape')
  have hz0Mem : mem z0 (configSetVal hZFC (n + 1)) := by
    refine (mem_prodSet hZFC _ _ _).mpr ⟨numeralSet hZFC q',
      (mem_numeralSet_iff hZFC (n + 1) _).mpr ⟨q', hq', rfl⟩, kpairSet hZFC pos' tape',
      (mem_prodSet hZFC _ _ _).mpr ⟨pos', hpos', tape',
        (mem_functionSet hZFC _ _ _).mpr htape', rfl⟩, rfl⟩
  have htEq : valueSet hZFC (instructionTableSet hZFC M_tm)
      (kpairSet hZFC (pi1Set hZFC (kpairSet hZFC (numeralSet hZFC qn) (kpairSet hZFC pos tape)))
        (valueSet hZFC (pi2Set hZFC (pi2Set hZFC (kpairSet hZFC (numeralSet hZFC qn) (kpairSet hZFC pos tape))))
          (pi1Set hZFC (pi2Set hZFC (kpairSet hZFC (numeralSet hZFC qn) (kpairSet hZFC pos tape)))))) =
      kpairSet hZFC (numeralSet hZFC q') (kpairSet hZFC (numeralSet hZFC w) (numeralSet hZFC d)) := by
    rw [pi1Set_kpair, pi2Set_kpair, pi1Set_kpair, pi2Set_kpair, hsymEq, htVal]
  refine ⟨z0, ⟨hz0Mem, (eval_nextConfig hZFC M_tm _ _).mpr ?_⟩, ?_⟩
  · refine ⟨hz, hz0Mem, ?_⟩
    dsimp only
    rw [htEq]
    simp only [z0, pi1Set_kpair, pi2Set_kpair]
    refine ⟨trivial, ?_, ht'pos, ht'other⟩
    have hd3 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd3 with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro z' ⟨hz'Mem, hnc⟩
    have ⟨_, _, hq1, hdir, ht1, ht2⟩ := (eval_nextConfig hZFC M_tm _ _).mp hnc
    rw [htEq] at hq1 hdir ht1
    simp only [pi1Set_kpair, pi2Set_kpair] at hq1 hdir ht1 ht2
    obtain ⟨qz', _, rest', hrest', rfl⟩ := (mem_prodSet hZFC _ _ z').mp hz'Mem
    obtain ⟨posz', _, tapez', htapez'Mem, rfl⟩ := (mem_prodSet hZFC _ _ rest').mp hrest'
    simp only [pi1Set_kpair, pi2Set_kpair] at hq1 hdir ht1 ht2
    have htapez' : IsFuncModel hZFC tapez' (integersSet hZFC) (numeralSet hZFC 2) :=
      (mem_functionSet hZFC _ _ _).mp htapez'Mem
    have hposEq : posz' = pos' := by
      rcases hdir with ⟨hd0, hp⟩ | ⟨hd1, hp⟩ | ⟨hd2, hp⟩
      · have : d = 0 := numeralSet_inj hZFC hd0
        subst this; exact hp
      · have : d = 1 := numeralSet_inj hZFC hd1
        subst this; exact hp
      · have : d = 2 := numeralSet_inj hZFC hd2
        subst this; exact hp
    have htapeEq : tapez' = tape' := by
      apply func_ext hZFC htapez' htape'
      intro k hk
      by_cases hkp : k = pos
      · subst hkp; rw [ht1, ht'pos]
      · rw [ht2 k hk hkp, ht'other k hk hkp]
    rw [hq1, hposEq, htapeEq]

private lemma exists_nextStepSet (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) :
    ∃ p : M, IsFuncModel hZFC p (configSetVal hZFC (n + 1)) (configSetVal hZFC (n + 1)) ∧
      ∀ e, mem e p ↔ ∃ z, mem z (configSetVal hZFC (n + 1)) ∧
        ∃ z', mem z' (configSetVal hZFC (n + 1)) ∧
          e = kpairSet hZFC z z' ∧
          evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
  let C := configSetVal hZFC (n + 1)
  let φ : SetTheorySemiproposition 1 :=
    “e. ∃ z ∈ &0, ∃ z' ∈ &0, !(Rewriting.emb kpair.dfn) e z z' ∧
      !(Rewriting.emb (nextConfig (n + 1) (instructionTable M_tm))) z' z”
  obtain ⟨p, hp⟩ := zfc_sep hZFC φ (fun _ => C) (prodSet hZFC C C)
  have hmem : ∀ e, mem e p ↔ ∃ z, mem z C ∧ ∃ z', mem z' C ∧
      e = kpairSet hZFC z z' ∧
      evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
    intro e
    refine (hp e).trans ?_
    have hφ : evalForm Eq mem ![e] (fun _ => C) φ ↔
        ∃ z, mem z C ∧ ∃ z', mem z' C ∧ e = kpairSet hZFC z z' ∧
          evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
      dsimp only [φ]
      rw [evalForm_bexsMem]
      apply exists_congr; intro z; apply and_congr_right; intro _
      rw [evalForm_bexsMem]
      apply exists_congr; intro z'; apply and_congr_right; intro _
      refine and_congr ?_ ?_
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun i : Fin 3 => evalTerm (z' :> z :> ![e]) (fun _ : ℕ => C)
            (((#2 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #0 :> ![]) i)) = ![e, z, z'] := by
          funext i; fin_cases i <;> rfl
        rw [hb]; exact eval_kpair_dfn hZFC e z z'
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun i : Fin 2 => evalTerm (z' :> z :> ![e]) (fun _ : ℕ => C)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> ![]) i)) = ![z', z] := by
          funext i; fin_cases i <;> rfl
        rw [hb]
    rw [hφ]
    constructor
    · exact And.right
    · rintro ⟨z, hz, z', hz', rfl, hnc⟩
      exact ⟨(mem_prodSet hZFC C C _).mpr ⟨z, hz, z', hz', rfl⟩, z, hz, z', hz', rfl, hnc⟩
  refine ⟨p, ⟨fun e he => ((hp e).mp he).1, fun z hz => ?_⟩, hmem⟩
  obtain ⟨z', ⟨hz'C, hnc⟩, huniq⟩ := nextConfig_existsUnique hZFC M_tm hz
  refine ⟨z', (hmem _).mpr ⟨z, hz, z', hz'C, rfl, hnc⟩, fun y hy => ?_⟩
  obtain ⟨z₁, _, z'₁, hz'₁C, heq, hnc₁⟩ := (hmem _).mp hy
  have ⟨h1, h2⟩ := kpairSet_inj hZFC heq
  subst h1; subst h2
  exact huniq y ⟨hz'₁C, hnc₁⟩

private noncomputable def nextStepSet (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : M :=
  (exists_nextStepSet hZFC M_tm).choose

private lemma nextStepSet_isFunc (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) :
    IsFuncModel hZFC (nextStepSet hZFC M_tm) (configSetVal hZFC (n + 1)) (configSetVal hZFC (n + 1)) :=
  (exists_nextStepSet hZFC M_tm).choose_spec.1

private lemma eval_nextStep (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (p : M) :
    evalForm Eq mem ![p] Empty.elim (nextStep (n + 1) (instructionTable M_tm)) ↔
      p = nextStepSet hZFC M_tm := by
  unfold nextStep
  have hC : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((configSet (n + 1)).nestFormulaeFunc ![]) ↔
      x = configSetVal hZFC (n + 1) := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (configSet (n + 1)) _ ![]]
    · exact eval_configSet hZFC (n + 1) x
    · intro j; exact j.elim0
  trans (∀ e, mem e p ↔ ∃ z, mem z (configSetVal hZFC (n + 1)) ∧
        ∃ z', mem z' (configSetVal hZFC (n + 1)) ∧
          e = kpairSet hZFC z z' ∧
          evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)))
  · apply forall_congr'; intro e
    rw [evalForm_iff]
    refine iff_congr ?_ ?_
    · exact evalForm_faf_mem mem (e :> ![p]) Empty.elim _ _ e p
        (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
    · rw [evalForm_faf_bexs mem (e :> ![p]) Empty.elim _ _ (configSetVal hZFC (n + 1)) (fun x => hC _ x)]
      apply exists_congr; intro z; apply and_congr_right; intro _
      rw [evalForm_faf_bexs mem (z :> configSetVal hZFC (n + 1) :> e :> ![p]) Empty.elim _ _
        (configSetVal hZFC (n + 1)) (fun x => hC _ x)]
      apply exists_congr; intro z'; apply and_congr_right; intro _
      let b := z' :> configSetVal hZFC (n + 1) :> z :> configSetVal hZFC (n + 1) :> e :> ![p]
      refine and_congr ?_ ?_
      · exact evalForm_faf_eq mem b Empty.elim _ _ e (kpairSet hZFC z z')
          (fun _ => evalForm_op_eq mem _ _ _ _)
          (fun k => by
            rw [evalForm_nestFormulaeFunc_unique mem k (e :> b) Empty.elim kpair.dfn _ ![z, z']]
            · exact eval_kpair_dfn hZFC k z z'
            · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _)
      · rw [evalForm_nestFormulae_unique mem b Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) _ ![z', z]]
        intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _
  · constructor
    · intro h
      apply zfc_ext hZFC
      intro e
      exact (h e).trans ((exists_nextStepSet hZFC M_tm).choose_spec.2 e).symm
    · rintro rfl e
      exact (exists_nextStepSet hZFC M_tm).choose_spec.2 e

-- ## Layer 5: ZF Recursion Theorem on `ω`, `orbit ↔ history`, and `OMA.solution`

private lemma zfc_orbit_iff_history (hZFC : ModelsZFC M mem) {C x₀ F : M}
    (hx₀ : mem x₀ C) (hF : IsFuncModel hZFC F C C) :
    ∃ O : M,
      (∀ z, mem z O ↔
        ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A) ∧
      (∀ h : M, mem h O ↔
        ∃ r : M, IsFuncModel hZFC r (ωSet hZFC) C ∧
          valueSet hZFC r (emptySet hZFC) = x₀ ∧
          (∀ t, mem t (ωSet hZFC) →
            valueSet hZFC r (succSet hZFC t) = valueSet hZFC F (valueSet hZFC r t)) ∧
          ∃ t, mem t (ωSet hZFC) ∧ valueSet hZFC r t = h) := by
  -- 1. Construct `O` by Separation on `C`
  let φO : SetTheorySemiproposition 1 :=
    “z. ∀ A, (&0 ∈ A ∧ ∀ y ∈ A, ∀ v, !(Rewriting.emb value.dfn) v &1 y → v ∈ A) → z ∈ A”
  let eO : ℕ → M := fun k => if k = 0 then x₀ else F
  obtain ⟨O, hO⟩ := zfc_sep hZFC φO eO C
  have hOspec : ∀ z, mem z O ↔
      ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A := by
    intro z
    have hφO : evalForm Eq mem ![z] eO φO ↔
        ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A := by
      dsimp only [φO]
      apply forall_congr'; intro A
      rw [evalForm_imply, evalForm_op_mem]
      refine imp_congr (and_congr (evalForm_op_mem mem _ _ _ _) ?_) Iff.rfl
      rw [evalForm_ballMem]
      apply forall_congr'; intro y; apply imp_congr Iff.rfl
      change (∀ v, evalForm Eq mem (v :> y :> A :> ![z]) eO _) ↔ _
      have hv : ∀ v, evalForm Eq mem (v :> y :> A :> ![z]) eO
          ((Rewriting.emb value.dfn ⇜ ![#0, &1, #1]) 🡒 “#0 ∈ #2”) ↔
          (v = valueSet hZFC F y → mem v A) := fun v => by
        rw [evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
        have hb : (fun i : Fin 3 => evalTerm (v :> y :> A :> ![z]) eO
            (((#0 : Semiterm ℒₛₑₜ ℕ 4) :> &1 :> #1 :> ![]) i)) = ![v, F, y] := by
          funext i; fin_cases i <;> rfl
        rw [hb]; exact imp_congr (eval_value_dfn hZFC v F y) Iff.rfl
      simp only [hv, forall_eq]
    refine (hO z).trans ?_
    rw [hφO]
    exact ⟨And.right, fun h => ⟨h C ⟨hx₀, fun y hy => (valueSet_mem_codomain hZFC hF hy).1⟩, h⟩⟩
  -- 2. Construct the unique recursion function `r : ω → C` via Separation on `ω × C`
  let φr : SetTheorySemiproposition 1 :=
    “p. ∀ s, ((∃ q, !(Rewriting.emb kpair.dfn) q &0 &1 ∧ q ∈ s) ∧
        ∀ t ∈ &2, ∀ y ∈ &3, ∀ q, !(Rewriting.emb kpair.dfn) q t y → q ∈ s →
          ∀ t', !(Rewriting.emb succ.dfn) t' t →
            ∀ y', !(Rewriting.emb value.dfn) y' &4 y →
              ∀ q', !(Rewriting.emb kpair.dfn) q' t' y' → q' ∈ s) → p ∈ s”
  let er : ℕ → M := fun k =>
    if k = 0 then emptySet hZFC
    else if k = 1 then x₀
    else if k = 2 then ωSet hZFC
    else if k = 3 then C
    else F
  let Good (s : M) : Prop :=
    mem (kpairSet hZFC (emptySet hZFC) x₀) s ∧
    ∀ t, mem t (ωSet hZFC) → ∀ y, mem y C →
      mem (kpairSet hZFC t y) s → mem (kpairSet hZFC (succSet hZFC t) (valueSet hZFC F y)) s
  obtain ⟨r, hr⟩ := zfc_sep hZFC φr er (prodSet hZFC (ωSet hZFC) C)
  have hrSpec : ∀ p, mem p r ↔ mem p (prodSet hZFC (ωSet hZFC) C) ∧ ∀ s, Good s → mem p s := by
    intro p
    refine (hr p).trans (and_congr_right fun _ => ?_)
    dsimp only [φr]
    apply forall_congr'; intro s
    rw [evalForm_imply, evalForm_op_mem]
    refine imp_congr (and_congr ?_ ?_) Iff.rfl
    · constructor
      · rintro ⟨q, hq, hqs⟩
        rw [evalForm_subst, evalForm_emb] at hq
        rw [evalForm_op_mem] at hqs
        have hb : (fun i : Fin 3 => evalTerm (q :> s :> ![p]) er
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> &0 :> &1 :> ![]) i)) = ![q, emptySet hZFC, x₀] := by
          funext i; fin_cases i <;> rfl
        rw [hb] at hq
        exact (eval_kpair_dfn hZFC q _ _).mp hq ▸ hqs
      · intro h0s
        refine ⟨kpairSet hZFC (emptySet hZFC) x₀, ?_, ?_⟩
        · rw [evalForm_subst, evalForm_emb]
          have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC (emptySet hZFC) x₀ :> s :> ![p]) er
              (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> &0 :> &1 :> ![]) i)) =
              ![kpairSet hZFC (emptySet hZFC) x₀, emptySet hZFC, x₀] := by
            funext i; fin_cases i <;> rfl
          rw [hb]; exact (eval_kpair_dfn hZFC _ _ _).mpr rfl
        · rw [evalForm_op_mem]; exact h0s
    · rw [evalForm_ballMem]
      apply forall_congr'; intro t; apply imp_congr Iff.rfl
      rw [evalForm_ballMem]
      apply forall_congr'; intro y; apply imp_congr Iff.rfl
      trans (∀ q, q = kpairSet hZFC t y → mem q s →
          mem (kpairSet hZFC (succSet hZFC t) (valueSet hZFC F y)) s)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro q
      rw [evalForm_imply, evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
      have hbk : (fun i : Fin 3 => evalTerm (q :> y :> t :> s :> ![p]) er
          (((#0 : Semiterm ℒₛₑₜ ℕ 5) :> #2 :> #1 :> ![]) i)) = ![q, t, y] := by
        funext i; fin_cases i <;> rfl
      rw [hbk]
      refine imp_congr (eval_kpair_dfn hZFC q t y) (imp_congr Iff.rfl ?_)
      trans (∀ t', t' = succSet hZFC t → mem (kpairSet hZFC t' (valueSet hZFC F y)) s)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro t'
      rw [evalForm_imply, evalForm_subst, evalForm_emb]
      have hbs : (fun i : Fin 2 => evalTerm (t' :> q :> y :> t :> s :> ![p]) er
          (((#0 : Semiterm ℒₛₑₜ ℕ 6) :> #3 :> ![]) i)) = ![t', t] := by
        funext i; fin_cases i <;> rfl
      rw [hbs]
      refine imp_congr (eval_succ_dfn hZFC t' t) ?_
      trans (∀ y', y' = valueSet hZFC F y → mem (kpairSet hZFC t' y') s)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro y'
      rw [evalForm_imply, evalForm_subst, evalForm_emb]
      have hbv : (fun i : Fin 3 => evalTerm (y' :> t' :> q :> y :> t :> s :> ![p]) er
          (((#0 : Semiterm ℒₛₑₜ ℕ 7) :> &4 :> #3 :> ![]) i)) = ![y', F, y] := by
        funext i; fin_cases i <;> rfl
      rw [hbv]
      refine imp_congr (eval_value_dfn hZFC y' F y) ?_
      trans (∀ q', q' = kpairSet hZFC t' y' → mem q' s)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro q'
      rw [evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
      have hbq' : (fun i : Fin 3 => evalTerm (q' :> y' :> t' :> q :> y :> t :> s :> ![p]) er
          (((#0 : Semiterm ℒₛₑₜ ℕ 8) :> #2 :> #1 :> ![]) i)) = ![q', t', y'] := by
        funext i; fin_cases i <;> rfl
      rw [hbq']; exact imp_congr (eval_kpair_dfn hZFC q' t' y') Iff.rfl
  have hrGood : Good r := by
    refine ⟨(hrSpec _).mpr ⟨(mem_prodSet hZFC _ _ _).mpr ⟨emptySet hZFC, emptySet_mem_ω hZFC, x₀, hx₀, rfl⟩,
        fun s hs => hs.1⟩, fun t ht y hy hty => (hrSpec _).mpr ⟨?_, fun s hs => ?_⟩⟩
    · exact (mem_prodSet hZFC _ _ _).mpr ⟨succSet hZFC t, succSet_mem_ω hZFC ht,
        valueSet hZFC F y, (valueSet_mem_codomain hZFC hF hy).1, rfl⟩
    · exact hs.2 t ht y hy (((hrSpec _).mp hty).2 s hs)
  have hdel : ∀ q : M, ∃ r' : M, ∀ p, mem p r' ↔ mem p r ∧ p ≠ q := by
    intro q
    let φd : SetTheorySemiproposition 1 := “p. p ≠ &0”
    obtain ⟨r', hr'⟩ := zfc_sep hZFC φd (fun _ => q) r
    refine ⟨r', fun p => (hr' p).trans (and_congr_right fun _ => ?_)⟩
    dsimp only [φd]
    rw [evalForm_neg, evalForm_op_eq]; rfl
  -- Prove `∀ t ∈ ω, ∃! y, mem (kpair t y) r` by induction on `ω`
  let φJ : SetTheorySemiproposition 1 :=
    “t. ∃! y, ∃ q, !(Rewriting.emb kpair.dfn) q t y ∧ q ∈ &0”
  have hφJ : ∀ t, evalForm Eq mem ![t] (fun _ => r) φJ ↔ ∃! y, mem (kpairSet hZFC t y) r := by
    intro t
    dsimp only [φJ]
    rw [evalForm_existsUnique]
    apply existsUnique_congr; intro y
    change (∃ q, evalForm Eq mem (q :> y :> ![t]) (fun _ => r) _ ∧
      evalForm Eq mem (q :> y :> ![t]) (fun _ => r) _) ↔ _
    constructor
    · rintro ⟨q, hq, hqr⟩
      rw [evalForm_subst, evalForm_emb] at hq
      rw [evalForm_op_mem] at hqr
      have hb : (fun i : Fin 3 => evalTerm (q :> y :> ![t]) (fun _ : ℕ => r)
          (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #2 :> #1 :> ![]) i)) = ![q, t, y] := by
        funext i; fin_cases i <;> rfl
      rw [hb] at hq
      exact (eval_kpair_dfn hZFC q t y).mp hq ▸ hqr
    · intro hy
      refine ⟨kpairSet hZFC t y, ?_, ?_⟩
      · rw [evalForm_subst, evalForm_emb]
        have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC t y :> y :> ![t]) (fun _ : ℕ => r)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #2 :> #1 :> ![]) i)) = ![kpairSet hZFC t y, t, y] := by
          funext i; fin_cases i <;> rfl
        rw [hb]; exact (eval_kpair_dfn hZFC _ t y).mpr rfl
      · rw [evalForm_op_mem]; exact hy
  have hrUniq : ∀ t, mem t (ωSet hZFC) → ∃! y, mem (kpairSet hZFC t y) r := by
    intro t ht
    refine (hφJ t).mp (ω_ind hZFC φJ (fun _ => r) ?_ ?_ t ht)
    · rw [hφJ]
      refine ⟨x₀, hrGood.1, fun y hy => ?_⟩
      by_contra hne
      obtain ⟨r', hr'⟩ := hdel (kpairSet hZFC (emptySet hZFC) y)
      have hr'Good : Good r' := by
        refine ⟨(hr' _).mpr ⟨hrGood.1, fun heq => hne (kpairSet_inj hZFC heq).2.symm⟩,
          fun u hu w hw huw => (hr' _).mpr ⟨hrGood.2 u hu w hw ((hr' _).mp huw).1, fun heq =>
            succSet_ne_emptySet hZFC u (kpairSet_inj hZFC heq).1⟩⟩
      exact ((hr' _).mp (((hrSpec _).mp hy).2 r' hr'Good)).2 rfl
    · intro u hu ih
      rw [hφJ] at ih ⊢
      obtain ⟨y, hy, hyUniq⟩ := ih
      have hyC : mem y C := by
        obtain ⟨_, _, y', hy'C, heq⟩ := (mem_prodSet hZFC _ _ _).mp ((hrSpec _).mp hy).1
        exact (kpairSet_inj hZFC heq).2 ▸ hy'C
      refine ⟨valueSet hZFC F y, hrGood.2 u hu y hyC hy, fun z hz => ?_⟩
      by_contra hne
      obtain ⟨r', hr'⟩ := hdel (kpairSet hZFC (succSet hZFC u) z)
      have hr'Good : Good r' := by
        refine ⟨(hr' _).mpr ⟨hrGood.1, fun heq => succSet_ne_emptySet hZFC u (kpairSet_inj hZFC heq).1.symm⟩,
          fun v hv w hw hvw => (hr' _).mpr ⟨hrGood.2 v hv w hw ((hr' _).mp hvw).1, fun heq => ?_⟩⟩
        have ⟨hvu, hzw⟩ := kpairSet_inj hZFC heq
        have hveq : v = u := succSet_inj hZFC hvu
        subst hveq
        have hweq : w = y := hyUniq w ((hr' _).mp hvw).1
        subst hweq
        exact hne hzw.symm
      exact ((hr' _).mp (((hrSpec _).mp hz).2 r' hr'Good)).2 rfl
  have hrFunc : IsFuncModel hZFC r (ωSet hZFC) C :=
    ⟨fun p hp => ((hrSpec p).mp hp).1, hrUniq⟩
  have hr0 : valueSet hZFC r (emptySet hZFC) = x₀ :=
    valueSet_eq_of_unique hZFC hrGood.1 fun y hy => by
      obtain ⟨y₀, hy₀, huniq⟩ := hrUniq (emptySet hZFC) (emptySet_mem_ω hZFC)
      rw [huniq y hy, ← huniq x₀ hrGood.1]
  have hrStep : ∀ t, mem t (ωSet hZFC) →
      valueSet hZFC r (succSet hZFC t) = valueSet hZFC F (valueSet hZFC r t) := by
    intro t ht
    have ⟨hrtC, hrtMem⟩ := valueSet_mem_codomain hZFC hrFunc ht
    have hsuccMem := hrGood.2 t ht (valueSet hZFC r t) hrtC hrtMem
    apply valueSet_eq_of_unique hZFC hsuccMem
    intro y hy
    obtain ⟨y₀, _, huniq⟩ := hrUniq (succSet hZFC t) (succSet_mem_ω hZFC ht)
    rw [huniq y hy, ← huniq _ hsuccMem]
  -- 3. Prove `mem h O ↔ ∃ r' ... ∧ ∃ t ∈ ω, r'(t) = h`
  refine ⟨O, hOspec, fun h => ⟨?_, ?_⟩⟩
  · intro hhO
    -- `R = range(r) ∩ C` is closed under `F` and contains `x₀`
    let φR : SetTheorySemiproposition 1 :=
      “y. ∃ t ∈ &0, ∃ q, !(Rewriting.emb kpair.dfn) q t y ∧ q ∈ &1”
    obtain ⟨R, hR⟩ := zfc_sep hZFC φR (fun k => if k = 0 then ωSet hZFC else r) C
    have hRmem : ∀ y, mem y R ↔ mem y C ∧ ∃ t, mem t (ωSet hZFC) ∧ valueSet hZFC r t = y := by
      intro y
      refine (hR y).trans (and_congr_right fun _ => ?_)
      dsimp only [φR]
      rw [evalForm_bexsMem]
      apply exists_congr; intro t; apply and_congr_right; intro ht
      change (∃ q, evalForm Eq mem (q :> t :> ![y]) (fun k => if k = 0 then ωSet hZFC else r) _ ∧
        evalForm Eq mem (q :> t :> ![y]) (fun k => if k = 0 then ωSet hZFC else r) _) ↔ _
      constructor
      · rintro ⟨q, hq, hqr⟩
        rw [evalForm_subst, evalForm_emb] at hq
        rw [evalForm_op_mem] at hqr
        have hb : (fun i : Fin 3 => evalTerm (q :> t :> ![y]) (fun k => if k = 0 then ωSet hZFC else r)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) = ![q, t, y] := by
          funext i; fin_cases i <;> rfl
        rw [hb] at hq
        have hty : mem (kpairSet hZFC t y) r := (eval_kpair_dfn hZFC q t y).mp hq ▸ hqr
        obtain ⟨y₀, hy₀, huniq⟩ := hrUniq t ht
        rw [valueSet_eq_of_unique hZFC hy₀ huniq, ← huniq y hty]
      · rintro rfl
        refine ⟨kpairSet hZFC t (valueSet hZFC r t), ?_, ?_⟩
        · rw [evalForm_subst, evalForm_emb]
          have hb : (fun i : Fin 3 => evalTerm (kpairSet hZFC t (valueSet hZFC r t) :> t :> ![valueSet hZFC r t])
              (fun k => if k = 0 then ωSet hZFC else r)
              (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) =
              ![kpairSet hZFC t (valueSet hZFC r t), t, valueSet hZFC r t] := by
            funext i; fin_cases i <;> rfl
          rw [hb]; exact (eval_kpair_dfn hZFC _ _ _).mpr rfl
        · rw [evalForm_op_mem]; exact (valueSet_mem_codomain hZFC hrFunc ht).2
    have hRclosed : mem x₀ R ∧ ∀ y, mem y R → mem (valueSet hZFC F y) R := by
      refine ⟨(hRmem x₀).mpr ⟨hx₀, emptySet hZFC, emptySet_mem_ω hZFC, hr0⟩, fun y hy => ?_⟩
      obtain ⟨hyC, t, ht, rfl⟩ := (hRmem y).mp hy
      exact (hRmem _).mpr ⟨(valueSet_mem_codomain hZFC hF hyC).1,
        succSet hZFC t, succSet_mem_ω hZFC ht, hrStep t ht⟩
    obtain ⟨_, t, ht, hrt⟩ := (hRmem h).mp ((hOspec h).mp hhO R hRclosed)
    exact ⟨r, hrFunc, hr0, hrStep, t, ht, hrt⟩
  · rintro ⟨r', _, hr'0, hr'Step, t₀, ht₀, rfl⟩
    rw [hOspec]
    intro A ⟨hx₀A, hAclosed⟩
    let φA : SetTheorySemiproposition 1 :=
      “t. ∀ v, !(Rewriting.emb value.dfn) v &0 t → v ∈ &1”
    have hφA : ∀ t, evalForm Eq mem ![t] (fun k => if k = 0 then r' else A) φA ↔
        mem (valueSet hZFC r' t) A := by
      intro t
      dsimp only [φA]
      trans (∀ v, v = valueSet hZFC r' t → mem v A)
      swap
      · simp only [forall_eq]
      apply forall_congr'; intro v
      rw [evalForm_imply, evalForm_subst, evalForm_emb, evalForm_op_mem]
      have hb : (fun i : Fin 3 => evalTerm (v :> ![t]) (fun k => if k = 0 then r' else A)
          (((#0 : Semiterm ℒₛₑₜ ℕ 2) :> &0 :> #1 :> ![]) i)) = ![v, r', t] := by
        funext i; fin_cases i <;> rfl
      rw [hb]; exact imp_congr (eval_value_dfn hZFC v r' t) Iff.rfl
    refine (hφA t₀).mp (ω_ind hZFC φA (fun k => if k = 0 then r' else A) ?_ ?_ t₀ ht₀)
    · rw [hφA, hr'0]; exact hx₀A
    · intro t ht iht
      rw [hφA] at iht ⊢
      rw [hr'Step t ht]
      exact hAclosed _ iht

private lemma eval_orbit (hZFC : ModelsZFC M mem) {C x₀ F O : M}
    (hF : IsFuncModel hZFC F C C)
    (hO : ∀ z, mem z O ↔
      ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A)
    (X : M) :
    evalForm Eq mem ![X, F, x₀] Empty.elim orbit ↔ X = O := by
  unfold orbit
  trans (True ∧ ∀ z, mem z X ↔ ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet hZFC F y) A) → mem z A)
  · refine and_congr ?_ ?_
    · rw [evalForm_nestFormulae_unique mem ![X, F, x₀] Empty.elim IsFunction.dfn _ ![F]]
      · exact iff_true_intro ((eval_IsFunction_dfn hZFC F).mpr ⟨C, C, hF⟩)
      · intro i a; fin_cases i; exact evalForm_op_eq mem _ _ _ _
    · apply forall_congr'; intro z
      rw [evalForm_iff]
      refine iff_congr ?_ ?_
      · exact evalForm_faf_mem mem (z :> ![X, F, x₀]) Empty.elim _ _ z X
          (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
      · apply forall_congr'; intro A
        rw [evalForm_imply]
        let bA := A :> z :> ![X, F, x₀]
        refine imp_congr (and_congr ?_ ?_) ?_
        · exact evalForm_faf_mem mem bA Empty.elim _ _ x₀ A
            (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
        · rw [evalForm_faf_ball mem bA Empty.elim _ _ A (fun _ => evalForm_op_eq mem _ _ _ _)]
          apply forall_congr'; intro y; apply imp_congr Iff.rfl
          exact evalForm_faf_mem mem (y :> A :> bA) Empty.elim _ _ (valueSet hZFC F y) A
            (fun v => by
              rw [evalForm_nestFormulaeFunc_unique mem v (y :> A :> bA) Empty.elim value.dfn _ ![F, y]]
              · exact eval_value_dfn hZFC v F y
              · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _)
            (fun _ => evalForm_op_eq mem _ _ _ _)
        · exact evalForm_faf_mem mem bA Empty.elim _ _ z A
            (fun _ => evalForm_op_eq mem _ _ _ _) (fun _ => evalForm_op_eq mem _ _ _ _)
  · simp only [true_and]
    constructor
    · intro h
      apply zfc_ext hZFC
      intro z
      exact (h z).trans (hO z).symm
    · rintro rfl z
      exact hO z

-- Equivalence of `halts M_tm` and `history n M_tm` in EVERY model `(M, mem) ⊧ 𝗭𝗙𝗖`!
private def historySentence (n : ℕ) [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : SetTheorySentence :=
  f“∃ r ∈ !function.dfn (!(configSet (n + 1))) (!isω),
    !value.dfn r (!zero) = (!initialConfig) ∧
    (∀ t ∈ !isω, !value.dfn r (!succ.dfn t) =
      !value.dfn (!(nextStep (n + 1) (instructionTable M_tm))) (!value.dfn r t)) ∧
    ∃ t ∈ !isω, ∃ m ∈ !integers, ∃ g ∈ !function.dfn (!(numeral 2)) (!integers),
      !value.dfn r t = !kpair.dfn (!(numeral n)) (!kpair.dfn m g)”

private lemma models_halts_iff_history (hZFC : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) :
    ModelsSentence M mem (halts M_tm) ↔ ModelsSentence M mem (historySentence n M_tm) := by
  let C := configSetVal hZFC (n + 1)
  let x₀ := initialConfigSet hZFC
  let F := nextStepSet hZFC M_tm
  have hx₀ : mem x₀ C := initialConfigSet_mem hZFC n
  have hF : IsFuncModel hZFC F C C := nextStepSet_isFunc hZFC M_tm
  obtain ⟨O, hOspec, hOiff⟩ := zfc_orbit_iff_history hZFC hx₀ hF
  -- Common nested-constant helpers in arbitrary context `b`
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim integers _ ![]]
    · exact eval_integers hZFC x
    · intro j; exact j.elim0
  have hω : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (isω.nestFormulaeFunc ![]) ↔
      x = ωSet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim isω _ ![]]
    · exact eval_isω hZFC x
    · intro j; exact j.elim0
  have hnum : ∀ (r : ℕ) {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral r).nestFormulaeFunc ![]) ↔
      x = numeralSet hZFC r := fun r {_} b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (numeral r) _ ![]]
    · exact eval_numeral hZFC r x
    · intro j; exact j.elim0
  have hC : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((configSet (n + 1)).nestFormulaeFunc ![]) ↔
      x = C := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (configSet (n + 1)) _ ![]]
    · exact eval_configSet hZFC (n + 1) x
    · intro j; exact j.elim0
  have hFdfn : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim ((nextStep (n + 1) (instructionTable M_tm)).nestFormulaeFunc ![]) ↔
        x = F := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim (nextStep (n + 1) (instructionTable M_tm)) _ ![]]
    · exact eval_nextStep hZFC M_tm x
    · intro j; exact j.elim0
  have hx₀dfn : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim (initialConfig.nestFormulaeFunc ![]) ↔ x = x₀ := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim initialConfig _ ![]]
    · exact eval_initialConfig hZFC x
    · intro j; exact j.elim0
  have h0dfn : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim (zero.nestFormulaeFunc ![]) ↔ x = emptySet hZFC := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim zero _ ![]]
    · exact eq_emptySet_iff hZFC x
    · intro j; exact j.elim0
  have hTapeSet : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim
        (function.dfn.nestFormulaeFunc ![(numeral 2).nestFormulaeFunc ![], integers.nestFormulaeFunc ![]]) ↔
        x = functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC) := fun b x => by
    rw [evalForm_nestFormulaeFunc_unique mem x b Empty.elim function.dfn _
      ![numeralSet hZFC 2, integersSet hZFC]]
    · exact eval_function_dfn hZFC x _ _
    · intro i a; fin_cases i
      · exact hnum 2 b a
      · exact hZ b a
  -- 1. Evaluate `halts M_tm`
  have hHalts : ModelsSentence M mem (halts M_tm) ↔
      ∃ m, mem m (integersSet hZFC) ∧
        ∃ g, mem g (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)) ∧
          mem (kpairSet hZFC (numeralSet hZFC n) (kpairSet hZFC m g)) O := by
    unfold ModelsSentence halts
    rw [evalForm_faf_bexs mem Fin.elim0 Empty.elim _ _ (integersSet hZFC) (fun x => hZ _ x)]
    apply exists_congr; intro m; apply and_congr_right; intro _
    rw [evalForm_faf_bexs mem (m :> integersSet hZFC :> Fin.elim0) Empty.elim _ _
      (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)) (fun x => hTapeSet _ x)]
    apply exists_congr; intro g; apply and_congr_right; intro _
    let b := g :> functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC) :> m :> integersSet hZFC :> Fin.elim0
    exact evalForm_faf_mem mem b Empty.elim _ _
      (kpairSet hZFC (numeralSet hZFC n) (kpairSet hZFC m g)) O
      (fun k => by
        rw [evalForm_nestFormulaeFunc_unique mem k b Empty.elim kpair.dfn _
          ![numeralSet hZFC n, kpairSet hZFC m g]]
        · exact eval_kpair_dfn hZFC k _ _
        · intro i a; fin_cases i
          · exact hnum n b a
          · change evalForm Eq mem (a :> b) Empty.elim (kpair.dfn.nestFormulaeFunc ![“#0 = #3”, “#0 = #1”]) ↔ _
            rw [evalForm_nestFormulaeFunc_unique mem a b Empty.elim kpair.dfn _ ![m, g]]
            · exact eval_kpair_dfn hZFC a m g
            · intro j c; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
      (fun X => by
        rw [evalForm_nestFormulaeFunc_unique mem X (_ :> b) Empty.elim orbit _ ![F, x₀]]
        · exact eval_orbit hZFC hF hOspec X
        · intro i a; fin_cases i
          · exact hFdfn (_ :> b) a
          · exact hx₀dfn (_ :> b) a)
  -- 2. Evaluate `historySentence n M_tm`
  have hHist : ModelsSentence M mem (historySentence n M_tm) ↔
      ∃ r, IsFuncModel hZFC r (ωSet hZFC) C ∧
        valueSet hZFC r (emptySet hZFC) = x₀ ∧
        (∀ t, mem t (ωSet hZFC) → valueSet hZFC r (succSet hZFC t) = valueSet hZFC F (valueSet hZFC r t)) ∧
        ∃ t, mem t (ωSet hZFC) ∧ ∃ m, mem m (integersSet hZFC) ∧
          ∃ g, mem g (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)) ∧
            valueSet hZFC r t = kpairSet hZFC (numeralSet hZFC n) (kpairSet hZFC m g) := by
    unfold ModelsSentence historySentence
    rw [evalForm_faf_bexs mem Fin.elim0 Empty.elim _ _ (functionSet hZFC C (ωSet hZFC)) (fun x => by
      rw [evalForm_nestFormulaeFunc_unique mem x Fin.elim0 Empty.elim function.dfn _ ![C, ωSet hZFC]]
      · exact eval_function_dfn hZFC x C (ωSet hZFC)
      · intro i a; fin_cases i
        · exact hC Fin.elim0 a
        · exact hω Fin.elim0 a)]
    apply exists_congr; intro r
    rw [mem_functionSet hZFC]
    apply and_congr_right; intro _
    let br := r :> functionSet hZFC C (ωSet hZFC) :> Fin.elim0
    refine and_congr ?_ (and_congr ?_ ?_)
    · -- `r(0) = x₀`
      exact evalForm_faf_eq mem br Empty.elim _ _ (valueSet hZFC r (emptySet hZFC)) x₀
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v br Empty.elim value.dfn _ ![r, emptySet hZFC]]
          · exact eval_value_dfn hZFC v r _
          · intro i a; fin_cases i
            · exact evalForm_op_eq mem _ _ _ _
            · exact h0dfn br a)
        (fun x => hx₀dfn (_ :> br) x)
    · -- `∀ t ∈ ω, r(succ t) = F(r(t))`
      rw [evalForm_faf_ball mem br Empty.elim _ _ (ωSet hZFC) (fun x => hω br x)]
      apply forall_congr'; intro t; apply imp_congr Iff.rfl
      let bt := t :> ωSet hZFC :> br
      exact evalForm_faf_eq mem bt Empty.elim _ _
        (valueSet hZFC r (succSet hZFC t)) (valueSet hZFC F (valueSet hZFC r t))
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v bt Empty.elim value.dfn _ ![r, succSet hZFC t]]
          · exact eval_value_dfn hZFC v r _
          · intro i a; fin_cases i
            · exact evalForm_op_eq mem _ _ _ _
            · change evalForm Eq mem (a :> bt) Empty.elim (succ.dfn.nestFormulaeFunc ![“#0 = #1”]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem a bt Empty.elim succ.dfn _ ![t]]
              · exact eval_succ_dfn hZFC a t
              · intro j c; fin_cases j; exact evalForm_op_eq mem _ _ _ _)
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v (_ :> bt) Empty.elim value.dfn _ ![F, valueSet hZFC r t]]
          · exact eval_value_dfn hZFC v F _
          · intro i a; fin_cases i
            · exact hFdfn (_ :> bt) a
            · change evalForm Eq mem (a :> _ :> bt) Empty.elim (value.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #2”]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem a (_ :> bt) Empty.elim value.dfn _ ![r, t]]
              · exact eval_value_dfn hZFC a r t
              · intro j c; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
    · -- `∃ t ∈ ω, ∃ m ∈ ℤ, ∃ g ∈ 2^ℤ, r(t) = ⟨n, ⟨m, g⟩⟩`
      rw [evalForm_faf_bexs mem br Empty.elim _ _ (ωSet hZFC) (fun x => hω br x)]
      apply exists_congr; intro t; apply and_congr_right; intro _
      let bt := t :> ωSet hZFC :> br
      rw [evalForm_faf_bexs mem bt Empty.elim _ _ (integersSet hZFC) (fun x => hZ bt x)]
      apply exists_congr; intro m; apply and_congr_right; intro _
      let bm := m :> integersSet hZFC :> bt
      rw [evalForm_faf_bexs mem bm Empty.elim _ _
        (functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC)) (fun x => hTapeSet bm x)]
      apply exists_congr; intro g; apply and_congr_right; intro _
      let bg := g :> functionSet hZFC (numeralSet hZFC 2) (integersSet hZFC) :> bm
      exact evalForm_faf_eq mem bg Empty.elim _ _
        (valueSet hZFC r t) (kpairSet hZFC (numeralSet hZFC n) (kpairSet hZFC m g))
        (fun v => by
          rw [evalForm_nestFormulaeFunc_unique mem v bg Empty.elim value.dfn _ ![r, t]]
          · exact eval_value_dfn hZFC v r t
          · intro i a; fin_cases i <;> exact evalForm_op_eq mem _ _ _ _)
        (fun k => by
          rw [evalForm_nestFormulaeFunc_unique mem k (_ :> bg) Empty.elim kpair.dfn _
            ![numeralSet hZFC n, kpairSet hZFC m g]]
          · exact eval_kpair_dfn hZFC k _ _
          · intro i a; fin_cases i
            · exact hnum n (_ :> bg) a
            · change evalForm Eq mem (a :> _ :> bg) Empty.elim (kpair.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #2”]) ↔ _
              rw [evalForm_nestFormulaeFunc_unique mem a (_ :> bg) Empty.elim kpair.dfn _ ![m, g]]
              · exact eval_kpair_dfn hZFC a m g
              · intro j c; fin_cases j <;> exact evalForm_op_eq mem _ _ _ _)
  -- 3. Combine `hHalts`, `hHist`, and `hOiff`!
  rw [hHalts, hHist]
  constructor
  · rintro ⟨m, hm, g, hg, hmemO⟩
    obtain ⟨r, hrFunc, hr0, hrStep, t, ht, hrt⟩ := (hOiff _).mp hmemO
    exact ⟨r, hrFunc, hr0, hrStep, t, ht, m, hm, g, hg, hrt⟩
  · rintro ⟨r, hrFunc, hr0, hrStep, t, ht, m, hm, g, hg, hrt⟩
    exact ⟨m, hm, g, hg, (hOiff _).mpr ⟨r, hrFunc, hr0, hrStep, t, ht, hrt⟩⟩

end ZFCModel
end OMA.P_Constant14_c14_upper_bound_R2_H1

open OMA.R_Constant14_c14_upper_bound_R2_H2_R1
open C14UpperH1Proof OMA.P_Constant14_c14_upper_bound_R2_H1

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R2_H2_R1.H1 := by
  let M_tm := exTab.choose
  have safe : ¬ M_tm.IsHalting := by
    unfold M_tm
    rw [exTab.choose_spec]
    exact C14External.safe
  have hfwd : Entailment.Provable 𝗭𝗙𝗖 (halts M_tm 🡒 historySentence 230 M_tm) :=
    zfc_complete _ fun M mem hZFC =>
      (evalForm_imply Eq mem Fin.elim0 Empty.elim _ _).mpr
        (models_halts_iff_history hZFC M_tm).mp
  have hbwd : Entailment.Provable 𝗭𝗙𝗖 (historySentence 230 M_tm 🡒 halts M_tm) :=
    zfc_complete _ fun M mem hZFC =>
      (evalForm_imply Eq mem Fin.elim0 Empty.elim _ _).mpr
        (models_halts_iff_history hZFC M_tm).mpr
  refine ⟨?_, hfwd⟩
  intro hp
  obtain ⟨tr, ht, hf, he, hm, hne, hnm, ha, ho, hall, hex, sound⟩ := zfc_soundness_zfset
  have truth (σ : SetTheorySentence) (h : Entailment.Provable 𝗭𝗙𝗖 σ) :
      stdEv Fin.elim0 σ :=
    (tr_iff_stdEv tr ht hf he hm hne hnm ha ho hall hex σ Fin.elim0).mp (sound σ h)
  exact not_stdEv_halts M_tm safe ((stdEv_imp _ _ _).mp (truth _ hbwd) (truth _ hp))
