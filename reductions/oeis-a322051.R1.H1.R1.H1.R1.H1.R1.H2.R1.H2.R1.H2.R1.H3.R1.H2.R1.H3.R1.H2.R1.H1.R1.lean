import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387420
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383836

/-!
# Partition of diagonal entrance cardinality bound into outer wing and inner sector

Splits the three-level entrance zone `7*s ≤ x + y ≤ 7*s + 2`, `y < x`, `2*x - y ≤ 6*s + 10`
along the ray `2*x - y = 6*s` (`s = 2^m`):
1. `H1`: Pointwise occupancy agreement between `gen (3*2^m)` and `gen (7*2^m)` shifted by `(6*s, 6*s)`
   on the outer wing `6*s ≤ 2*x - y ≤ 6*s + 10` (provable directly via the five-step symmetry-conjugated
   dyadic cone bridge).
2. `H2`: The cardinality bound restricted to the strictly inner entrance `2*x - y < 6*s`.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a322051

/-- Pointwise occupancy equivalence on the outer wing `6*s ≤ 2*x - y ≤ 6*s + 10` of the entrance zone. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s := (2:ℤ)^m
    ∀ x y : ℤ, 7*s ≤ x + y → 6*s ≤ 2*x - y → 2*x - y ≤ 6*s + 10 →
      ((x, y) ∈ gen (3*2^m) ↔ (x + 6*s, y + 6*s) ∈ gen (7*2^m))

/-- Entrance cardinality inequality restricted to the inner cone `2*x - y < 6*s`. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s := (2:ℤ)^m
    let inner (p : ℤ × ℤ) := 7*s ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 7*s + 2 ∧
      p.2 < p.1 ∧ 2*p.1 - p.2 < 6*s
    let v : ℤ × ℤ := (6*s, 6*s)
    (((gen (7*2^m)).image (fun q => q - v)).filter inner).card ≤
      ((gen (3*2^m)).filter inner).card

lemma mem_unshift (z v : ℤ × ℤ) (t : ℕ) :
    z ∈ (gen t).image (fun q => q - v) ↔ z + v ∈ gen t := by
  rw [mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro h
    exact ⟨z + v, h, add_sub_cancel_right _ _⟩

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 m hm s zone v
  let wing (p : ℤ × ℤ) := 6*s ≤ 2*p.1 - p.2
  let A := (gen (3*2^m)).filter zone
  let B := ((gen (7*2^m)).image (fun q => q - v)).filter zone
  change B.card ≤ A.card
  have hsplitA : A.card = (A.filter wing).card + (A.filter (fun p => ¬ wing p)).card :=
    (card_filter_add_card_filter_not wing).symm
  have hsplitB : B.card = (B.filter wing).card + (B.filter (fun p => ¬ wing p)).card :=
    (card_filter_add_card_filter_not wing).symm
  have hwing_eq : B.filter wing = A.filter wing := by
    ext ⟨x, y⟩
    simp only [B, A, mem_filter, mem_unshift, v, Prod.mk_add_mk, zone, wing]
    constructor
    · rintro ⟨⟨hlive, hz1, hz2, hz3, hz4⟩, hw⟩
      exact ⟨⟨(h1 m hm x y hz1 hw hz4).mpr hlive, hz1, hz2, hz3, hz4⟩, hw⟩
    · rintro ⟨⟨hlive, hz1, hz2, hz3, hz4⟩, hw⟩
      exact ⟨⟨(h1 m hm x y hz1 hw hz4).mp hlive, hz1, hz2, hz3, hz4⟩, hw⟩
  let inner (p : ℤ × ℤ) := 7*s ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 7*s + 2 ∧
    p.2 < p.1 ∧ 2*p.1 - p.2 < 6*s
  have hinnerA : A.filter (fun p => ¬ wing p) = (gen (3*2^m)).filter inner := by
    ext p
    simp only [A, mem_filter, zone, wing, inner]
    exact ⟨fun ⟨⟨hg, hz1, hz2, hz3, _⟩, _⟩ => ⟨hg, hz1, hz2, hz3, by omega⟩,
           fun ⟨hg, hz1, hz2, hz3, _⟩ => ⟨⟨hg, hz1, hz2, hz3, by omega⟩, by omega⟩⟩
  have hinnerB : B.filter (fun p => ¬ wing p) =
      ((gen (7*2^m)).image (fun q => q - v)).filter inner := by
    ext p
    simp only [B, mem_filter, zone, wing, inner]
    exact ⟨fun ⟨⟨hg, hz1, hz2, hz3, _⟩, _⟩ => ⟨hg, hz1, hz2, hz3, by omega⟩,
           fun ⟨hg, hz1, hz2, hz3, _⟩ => ⟨⟨hg, hz1, hz2, hz3, by omega⟩, by omega⟩⟩
  have hle_in : (B.filter (fun p => ¬ wing p)).card ≤ (A.filter (fun p => ¬ wing p)).card := by
    rw [hinnerB, hinnerA]
    exact h2 m hm
  rw [hsplitB, hsplitA, hwing_eq]
  omega

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
