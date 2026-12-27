import OMAReductions.R_oeis_a094870_R1_H2_R1
import Mathlib

/-!
# Charging missing labels to positive displacement

Credit: @Zihanbubu. Source: https://oeis.org/A094870 and P. Hegarty,
Permutations avoiding arithmetic patterns, https://doi.org/10.37236/1792.
We use the prefix lemmas of @OriRune and the time window of @snowmanonice.

H1 is a finite inequality for arbitrary outputs, without any avoidance rule.
H2 samples only powers of two and measures total positive displacement,
not return times. The dyadic estimate pays for all missing labels up to
the cutoff, even if their first appearance is much later than twice the label.
-/

namespace OMA.R_oeis_a094870_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a094870 OMA.R_oeis_a094870_R1

def H1 : Prop :=
  ∀ (g : ℕ → ℕ) (m : ℕ),
    (#{j ∈ range m | m < g j})^2 ≤
      4 * ∑ j ∈ range m, (g j - (j+1))

def H2 : Prop :=
  ∀ C : ℕ, ∃ B : ℕ, ∀ q ≥ B,
    C * (∑ j ∈ range (2^q), (a (j+1) - (j+1))) ≤ (2^q)^2

theorem main : H1 → H2 → OMA.R_oeis_a094870_R1_H2_R1.H1 := by
  intro cost avg L
  let g := fun j : ℕ => a (j+1)
  let F := fun j : ℕ => (Icc 1 (j/2)).image
    (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0)
  have hinj : Function.Injective g := distinct F (fun _ => rfl)
  have pos (j : ℕ) : 0 < g j := (greedy F (fun _ => rfl) j).1
  obtain ⟨B, hb⟩ := avg (16*L^2)
  refine ⟨2^B, ?_⟩
  intro m hm
  let S := (Ioc (m/2) m).filter (fun t => t ∉ terms m ∧ t ∈ terms (2*t))
  let T := (range m).filter (fun j => ¬ m < g j)
  let V := (range m).filter (fun j => m < g j)
  have dis : Disjoint S (T.image g) := by
    rw [disjoint_left]
    intro t hs ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hs).2.1 (past (mem_range.mp (mem_filter.mp hj).1))
  have sub : S ∪ T.image g ⊆ Icc 1 m := by
    intro t ht
    rcases mem_union.mp ht with h | h
    · have hh := mem_Ioc.mp (mem_filter.mp h).1
      exact mem_Icc.mpr ⟨by omega, hh.2⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact mem_Icc.mpr ⟨pos j, le_of_not_gt (mem_filter.mp hj).2⟩
  have count : S.card ≤ V.card := by
    have h := card_le_card sub
    rw [card_union_of_disjoint dis, card_image_of_injective _ hinj, Nat.card_Icc] at h
    have e : V.card + T.card = m := by
      simpa only [card_range] using
        (card_filter_add_card_filter_not (s := range m) (fun j => m < g j))
    omega
  let q := Nat.log 2 m + 1
  have hi : m < 2^q := Nat.lt_pow_succ_log_self (by decide) m
  have lo : 2^q ≤ 2*m := by
    have h : 0 < 2^B := by positivity
    have hl := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
    unfold q
    rw [pow_succ]
    omega
  have hq : B ≤ q := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h.le).trans hm)) hi
  have tot := hb q hq
  have cross : S.card^2 ≤ 4 * ∑ j ∈ range (2^q), (a (j+1) - (j+1)) :=
    (Nat.pow_le_pow_left count 2).trans ((cost g m).trans
      (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (range_mono hi.le))))
  have sqb : (L*S.card)^2 ≤ m^2 := by
    have h := Nat.mul_le_mul_left (4*L^2) cross
    have h' := Nat.pow_le_pow_left lo 2
    nlinarith only [h, h', tot]
  change L*S.card ≤ m
  by_contra! h
  exact (not_lt_of_ge sqb) (Nat.pow_lt_pow_left h (by decide))

end OMA.R_oeis_a094870_R1_H2_R1_H1_R1
