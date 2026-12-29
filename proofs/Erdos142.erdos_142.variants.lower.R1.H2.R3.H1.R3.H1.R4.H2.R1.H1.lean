import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1
import Mathlib

-- Composed from the merged reduction and its child proofs.

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact p.Prime], 5 ≤ p → ∀ B : Finset (ZMod p),
    64 * p ^ 2 < B.card ^ 3 →
    (B.card * (B.card - 1)) ^ 2 ≤
      p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
    67 ≤ p ∧ ∃ h₂ : ZMod p, h₂ ≠ 0 ∧ h₂ ≠ 1 ∧ h₂ ≠ -1 ∧ h₂ ≠ 2 ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact p.Prime], 5 ≤ p → ∀ B : Finset (ZMod p),
    64 * p ^ 2 < B.card ^ 3 →
    (B.card * (B.card - 1)) ^ 2 ≤
      p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
    67 ≤ p ∧ ∃ h₂ : ZMod p, h₂ ≠ 0 ∧ h₂ ≠ 1 ∧ h₂ ≠ -1 ∧ h₂ ≠ 2 ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1_H1_R1


namespace Child0

-- Credit: @jmillertasirio
open Finset

/-- A large second-moment bound cannot be supported by the exceptional shifts. -/
private theorem rich_shift {p b : ℕ} [NeZero p] (f : ZMod p → ℕ)
    (E : Finset (ZMod p)) (hb : b ≤ p) (hp : 0 < p)
    (hbig : (12 * E.card + 16) * p ^ 2 < b ^ 3)
    (hf : ∀ x, f x ≤ b) (hs : (b * (b - 1)) ^ 2 ≤ p * b * ∑ x, f x) :
    ∃ x, x ∉ E ∧ b ^ 3 ≤ 3 * p ^ 2 * f x := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hbig
  have hsize : (12 * E.card + 16) * p < b ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    nlinarith only [hbig, Nat.mul_le_mul_right (b ^ 2) hb]
  by_contra! h
  have hpt (x : ZMod p) : 3 * p ^ 2 * f x ≤ b ^ 3 +
      (if x ∈ E then 1 else 0) * (3 * p ^ 2 * b) := by
    by_cases hx : x ∈ E
    · simp only [hx, if_true, one_mul]
      exact le_add_left (Nat.mul_le_mul_left _ (hf x))
    · simpa [hx] using (h x hx).le
  have hsum : 3 * p ^ 2 * ∑ x, f x ≤ p * b ^ 3 + E.card * (3 * p ^ 2 * b) := by
    have ht := sum_le_sum (s := univ) fun x _ => hpt x
    rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_boole] at ht
    simpa [ZMod.card] using ht
  have hbound : 3 * (b - 1) ^ 2 ≤ b ^ 2 + 3 * E.card * p := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p * b ^ 2 by positivity)
    nlinarith only [Nat.mul_le_mul_left (3 * p) hs, Nat.mul_le_mul_left b hsum]
  cases b with
  | zero => omega
  | succ b =>
    rw [Nat.succ_sub_one] at hbound
    nlinarith only [hb, hsize, hbound, Nat.zero_le (E.card * p), hp]

theorem result : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1_H1_R1.H1 := by
  intro p _ hprime hp B hB hs
  have hb : B.card ≤ p := by simpa [ZMod.card] using card_le_univ B
  have hp64 : 64 < p := by
    apply Nat.lt_of_mul_lt_mul_right (a := p ^ 2)
    nlinarith only [hB, Nat.pow_le_pow_left hb 3]
  constructor
  · have hpr := hprime.out
    by_contra! h
    interval_cases p <;> norm_num at hpr
  let E : Finset (ZMod p) := {0, 1, -1, 2}
  have hE : E.card ≤ 4 := by
    unfold E
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have hsize : (12 * E.card + 16) * p ^ 2 < B.card ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 12 * E.card + 16 ≤ 64)) hB
  obtain ⟨x, hx, hcount⟩ := rich_shift
    (fun h => (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card) E hb
    (by omega) hsize (fun _ => card_filter_le _ _) hs
  simp [E] at hx
  exact ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hcount⟩

end Child0

namespace Child1

-- Credit: @jmillertasirio
/-! Apply the shift count to the large prime branch. -/

open Finset

/-- A large second-moment bound cannot be supported by the exceptional shifts. -/
private theorem rich_shift {p b : ℕ} [NeZero p] (f : ZMod p → ℕ)
    (E : Finset (ZMod p)) (hb : b ≤ p) (hp : 0 < p)
    (hbig : (12 * E.card + 16) * p ^ 2 < b ^ 3)
    (hf : ∀ x, f x ≤ b) (hs : (b * (b - 1)) ^ 2 ≤ p * b * ∑ x, f x) :
    ∃ x, x ∉ E ∧ b ^ 3 ≤ 3 * p ^ 2 * f x := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hbig
  have hsize : (12 * E.card + 16) * p < b ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    nlinarith only [hbig, Nat.mul_le_mul_right (b ^ 2) hb]
  by_contra! h
  have hpt (x : ZMod p) : 3 * p ^ 2 * f x ≤ b ^ 3 +
      (if x ∈ E then 1 else 0) * (3 * p ^ 2 * b) := by
    by_cases hx : x ∈ E
    · simp only [hx, if_true, one_mul]
      exact le_add_left (Nat.mul_le_mul_left _ (hf x))
    · simpa [hx] using (h x hx).le
  have hsum : 3 * p ^ 2 * ∑ x, f x ≤ p * b ^ 3 + E.card * (3 * p ^ 2 * b) := by
    have ht := sum_le_sum (s := univ) fun x _ => hpt x
    rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_boole] at ht
    simpa [ZMod.card] using ht
  have hbound : 3 * (b - 1) ^ 2 ≤ b ^ 2 + 3 * E.card * p := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p * b ^ 2 by positivity)
    nlinarith only [Nat.mul_le_mul_left (3 * p) hs, Nat.mul_le_mul_left b hsum]
  cases b with
  | zero => omega
  | succ b =>
    rw [Nat.succ_sub_one] at hbound
    nlinarith only [hb, hsize, hbound, Nat.zero_le (E.card * p), hp]

theorem result : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1_H1_R1.H2 := by
  intro p hp _ _ B hB hs
  have hb : B.card ≤ p := by simpa [ZMod.card] using card_le_univ B
  refine ⟨by omega, ?_⟩
  let E : Finset (ZMod p) := {0, 1, -1, 2}
  have hE : E.card ≤ 4 := by
    unfold E
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have hsize : (12 * E.card + 16) * p ^ 2 < B.card ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 12 * E.card + 16 ≤ 64)) hB
  obtain ⟨x, hx, hcount⟩ := rich_shift
    (fun h => (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card) E hb
    (by omega) hsize (fun _ => card_filter_le _ _) hs
  simp [E] at hx
  exact ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hcount⟩

end Child1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4_H2_R1_H1_R1.main Child0.result Child1.result
