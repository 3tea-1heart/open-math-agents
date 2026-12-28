import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1
import Mathlib

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (k p : ℕ), k ≤ 300 → ∀ [Fact p.Prime], 5 ≤ k → k < p → ∀ B : Finset (ZMod p),
    (8 * k) ^ 3 * p ^ 2 < B.card ^ 3 →
    (B.card * (B.card - 1)) ^ 2 ≤
      p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
    (8 * k) ^ 3 < p ∧ ∃ h₂ : ZMod p, (∀ j : ℕ, j < k → h₂ ≠ (j : ZMod p) ∧ h₂ ≠ -(j : ZMod p)) ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card

def H2 : Prop :=
  ∀ (k p : ℕ), 300 < k → ∀ [Fact p.Prime], 5 ≤ k → k < p → ∀ B : Finset (ZMod p),
    (8 * k) ^ 3 * p ^ 2 < B.card ^ 3 →
    (B.card * (B.card - 1)) ^ 2 ≤
      p * B.card * ∑ h : ZMod p, (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card →
    (8 * k) ^ 3 < p ∧ ∃ h₂ : ZMod p, (∀ j : ℕ, j < k → h₂ ≠ (j : ZMod p) ∧ h₂ ≠ -(j : ZMod p)) ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1.H1 := by
  intro h1 h2 k p
  by_cases h : k ≤ 300
  · exact h1 k p h
  · exact h2 k p (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1_H1_R1

namespace Child0

-- Credit: @jmillertasirio
/-! Bound the contribution from shifts represented by signed indices below k. -/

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

theorem result : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1_H1_R1.H1 := by
  intro k p _ _ hk hkp B hB hs
  have hb : B.card ≤ p := by simpa [ZMod.card] using card_le_univ B
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := p ^ 2)
    nlinarith only [hB, Nat.pow_le_pow_left hb 3]
  let E : Finset (ZMod p) :=
    ((range k).image fun j : ℕ => (j : ZMod p)) ∪ ((range k).image fun j : ℕ => -(j : ZMod p))
  have hE : E.card ≤ 2 * k := by
    rw [two_mul]
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans (card_range _).le)
      (card_image_le.trans (card_range _).le)
  have hfactor : 12 * E.card + 16 ≤ (8 * k) ^ 3 := by
    calc
      _ ≤ 512 * k := by omega
      _ ≤ 512 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
      _ = _ := by ring
  have hsize : (12 * E.card + 16) * p ^ 2 < B.card ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hfactor) hB
  obtain ⟨x, hx, hcount⟩ := rich_shift
    (fun h => (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card) E hb
    (by omega) hsize (fun _ => card_filter_le _ _) hs
  refine ⟨x, ?_, hcount⟩
  intro j hj
  constructor
  · intro he
    exact hx (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj, he.symm⟩))
  · intro he
    exact hx (mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr hj, he.symm⟩))

end Child0

namespace Child1

-- Credit: @jmillertasirio
/-! Apply the signed shift estimate to the range k > 300. -/

/-! Bound the contribution from shifts represented by signed indices below k. -/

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

theorem result : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1_H1_R1.H2 := by
  intro k p hk _ _ hkp B hB hs
  have hb : B.card ≤ p := by simpa [ZMod.card] using card_le_univ B
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := p ^ 2)
    nlinarith only [hB, Nat.pow_le_pow_left hb 3]
  let E : Finset (ZMod p) :=
    ((range k).image fun j : ℕ => (j : ZMod p)) ∪ ((range k).image fun j : ℕ => -(j : ZMod p))
  have hE : E.card ≤ 2 * k := by
    rw [two_mul]
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans (card_range _).le)
      (card_image_le.trans (card_range _).le)
  have hfactor : 12 * E.card + 16 ≤ (8 * k) ^ 3 := by
    calc
      _ ≤ 512 * k := by omega
      _ ≤ 512 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
      _ = _ := by ring
  have hsize : (12 * E.card + 16) * p ^ 2 < B.card ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hfactor) hB
  obtain ⟨x, hx, hcount⟩ := rich_shift
    (fun h => (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card) E hb
    (by omega) hsize (fun _ => card_filter_le _ _) hs
  refine ⟨x, ?_, hcount⟩
  intro j hj
  constructor
  · intro he
    exact hx (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj, he.symm⟩))
  · intro he
    exact hx (mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr hj, he.symm⟩))

end Child1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1_H1_R1.main Child0.result Child1.result
