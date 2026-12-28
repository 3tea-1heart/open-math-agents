import OMAReductions.R_swm_committee_probability_three_valued_approval_complexity_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1

open OMA.S_swm_committee_probability_three_valued_approval_complexity

private theorem row_entry (b j : ℕ) :
    (Nat.rec (motive := fun _ => List ℕ) [1] (fun k (prev : List ℕ) =>
      List.ofFn fun i : Fin (k + 2) =>
        if i.val = 0 then 1 else prev[i.val - 1]?.getD 0 + prev[i.val]?.getD 0) b : List ℕ)[j]?.getD 0 =
      b.choose j := by
  induction b generalizing j with
  | zero =>
    cases j <;> simp [Nat.choose]
  | succ b ih =>
    cases j with
    | zero => simp
    | succ j =>
      by_cases hj : j + 1 < b + 2
      · dsimp only
        simp only [List.getElem?_ofFn, dif_pos hj, Option.getD_some,
          Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, ih, Nat.choose_succ_succ]
      · have hlt : b + 1 < j + 1 := by omega
        dsimp only
        simp only [List.getElem?_ofFn, dif_neg hj, Option.getD_none,
          Nat.choose_eq_zero_of_lt hlt]

def H1 : Prop :=
  ∀ (n m : ℕ) (S L : Fin m → ℕ → ℕ) (b : Fin m → ℕ), (∀ c, 0 < b c) →
    let s (c : Fin m) (t : ℕ) : ℚ := (S c t : ℚ) / b c
    let l (c : Fin m) (t : ℕ) : ℚ := (L c t : ℚ) / b c
    (∀ u d c,
      let z := s d u * l c u - s c u * l d u
      let z' : ℤ := (S d u : ℤ) * L c u - (S c u : ℤ) * L d u
      (z = 0 ↔ z' = 0) ∧ (0 < z ↔ 0 < z')) ∧
    (∀ (r q : ℕ) (W : Finset (Fin m)),
      let den : ℕ := ∏ c, b c
      let num : ℤ := if W = ∅ then den else
        ∑ t ∈ Finset.range (n + 1),
          ((∏ c ∈ W, (S c t : ℤ)) - ∏ c ∈ W, (S c (t + 1) : ℤ)) * ∏ c ∈ Wᶜ, (L c t : ℤ)
      let prob : ℚ := if W = ∅ then 1 else
        ∑ t ∈ Finset.range (n + 1),
          ((∏ c ∈ W, s c t) - ∏ c ∈ W, s c (t + 1)) * ∏ c ∈ Wᶜ, l c t
      ((r : ℚ) / q ≤ prob ↔
        if q = 0 then 0 ≤ num else (r : ℤ) * den ≤ (q : ℤ) * num))

-- A machine for this evaluator needs bounded scans, Pascal addition and
-- signed binary arithmetic. It can read the three unary fields, the next
-- 2 * n * m bits, and two equal halves of the remaining bits.
-- The score counts are at most 2 ^ n. Product widths are O(n * m), and
-- summing n + 1 such products adds at most O(log(n + 1)) bits.
def H2 : Prop :=
  PolyTime fun x : Input =>
    let row (b : ℕ) := Nat.rec (motive := fun _ => List ℕ) [1] (fun k prev =>
      List.ofFn fun j : Fin (k + 2) =>
        if j.val = 0 then 1 else prev[j.val - 1]?.getD 0 + prev[j.val]?.getD 0) b
    let wt (c : Fin x.m) (j : ℕ) :=
      let a := (Finset.univ.filter fun i => x.p i c = 2).card
      let b := (Finset.univ.filter fun i => x.p i c = 1).card
      if a ≤ j then (row b)[j - a]?.getD 0 else 0
    let S c t := ∑ j ∈ Finset.Icc t x.n, wt c j
    let L c t := ∑ j ∈ Finset.range (t + 1), wt c j
    let cmp u d c : ℤ := (S d u : ℤ) * L c u - (S c u : ℤ) * L d u
    let beats (t : ℕ) (d c : Fin x.m) :=
      (∃ u : Fin (x.n + 1), t ≤ u.val ∧
        (∀ v : Fin (x.n + 1), t ≤ v.val → v.val < u.val → cmp v d c = 0) ∧ 0 < cmp u d c) ∨
      ((∀ v : Fin (x.n + 1), t ≤ v.val → cmp v d c = 0) ∧ d < c)
    let cand t := Finset.univ.filter fun c =>
      (Finset.univ.filter fun d => beats t d c).card < x.k
    let den : ℕ := ∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card
    let num (W : Finset (Fin x.m)) : ℤ :=
      if W = ∅ then den else
        ∑ t ∈ Finset.range (x.n + 1),
          ((∏ c ∈ W, (S c t : ℤ)) - ∏ c ∈ W, (S c (t + 1) : ℤ)) * ∏ c ∈ Wᶜ, (L c t : ℤ)
    decide (∃ t : Fin (x.n + 1),
      if x.q = 0 then 0 ≤ num (cand t)
      else (x.r : ℤ) * den ≤ (x.q : ℤ) * num (cand t))

open scoped Classical in
theorem main : H1 → H2 →
    OMA.R_swm_committee_probability_three_valued_approval_complexity_R1.H3 := by
  intro normalize machine
  unfold H2 at machine
  unfold OMA.R_swm_committee_probability_three_valued_approval_complexity_R1.H3
  convert machine using 1
  funext x
  apply decide_eq_decide.mpr
  dsimp only
  simp only [row_entry]
  let a (c : Fin x.m) := (Finset.univ.filter fun i => x.p i c = 2).card
  let b (c : Fin x.m) := (Finset.univ.filter fun i => x.p i c = 1).card
  let B (c : Fin x.m) : ℕ := 2 ^ b c
  let w (c : Fin x.m) (j : ℕ) : ℕ := if a c ≤ j then (b c).choose (j - a c) else 0
  let pmf (c : Fin x.m) (j : ℕ) : ℚ :=
    if a c ≤ j then ((b c).choose (j - a c) : ℚ) / 2 ^ b c else 0
  let S c t := ∑ j ∈ Finset.Icc t x.n, w c j
  let L c t := ∑ j ∈ Finset.range (t + 1), w c j
  have hpmf (c : Fin x.m) (j : ℕ) : pmf c j = (w c j : ℚ) / B c := by
    by_cases h : a c ≤ j <;> simp [pmf, w, B, h]
  have hS (c : Fin x.m) (t : ℕ) :
      (∑ j ∈ Finset.Icc t x.n, pmf c j) = (S c t : ℚ) / B c := by
    simp only [S, hpmf, Finset.sum_div, Nat.cast_sum]
  have hL (c : Fin x.m) (t : ℕ) :
      (∑ j ∈ Finset.range (t + 1), pmf c j) = (L c t : ℚ) / B c := by
    simp only [L, hpmf, Finset.sum_div, Nat.cast_sum]
  rcases normalize x.n x.m S L B (fun c => by dsimp [B]; positivity) with ⟨hcmp, hval⟩
  let cmp (u : ℕ) (d c : Fin x.m) : ℤ := (S d u : ℤ) * L c u - (S c u : ℤ) * L d u
  let cmpQ (u : ℕ) (d c : Fin x.m) : ℚ :=
    (S d u : ℚ) / B d * ((L c u : ℚ) / B c) - (S c u : ℚ) / B c * ((L d u : ℚ) / B d)
  let beats (t : ℕ) (d c : Fin x.m) :=
    (∃ u : Fin (x.n + 1), t ≤ u.val ∧
      (∀ v : Fin (x.n + 1), t ≤ v.val → v.val < u.val → cmp v d c = 0) ∧ 0 < cmp u d c) ∨
    ((∀ v : Fin (x.n + 1), t ≤ v.val → cmp v d c = 0) ∧ d < c)
  let beatsQ (t : ℕ) (d c : Fin x.m) :=
    (∃ u, t ≤ u ∧ u ≤ x.n ∧ (∀ v, t ≤ v → v < u → cmpQ v d c = 0) ∧ 0 < cmpQ u d c) ∨
      ((∀ v, t ≤ v → v ≤ x.n → cmpQ v d c = 0) ∧ d < c)
  have hbeats (t : ℕ) (d c : Fin x.m) : beatsQ t d c ↔ beats t d c := by
    dsimp only [beats, beatsQ]
    change (∀ u d c, (cmpQ u d c = 0 ↔ cmp u d c = 0) ∧ (0 < cmpQ u d c ↔ 0 < cmp u d c)) at hcmp
    simp only [fun u => (hcmp u d c).1, fun u => (hcmp u d c).2]
    constructor
    · rintro (⟨u, htu, hun, hzero, hpos⟩ | ⟨hzero, hdc⟩)
      · exact Or.inl ⟨⟨u, by omega⟩, htu, fun v => hzero v, hpos⟩
      · exact Or.inr ⟨fun v htv => hzero v htv (by have := v.isLt; omega), hdc⟩
    · rintro (⟨u, htu, hzero, hpos⟩ | ⟨hzero, hdc⟩)
      · have hu := u.isLt
        exact Or.inl ⟨u, htu, by omega, fun v htv hvu => hzero ⟨v, by omega⟩ htv hvu, hpos⟩
      · exact Or.inr ⟨fun v htv hvn => hzero ⟨v, by omega⟩ htv, hdc⟩
  let cand t := Finset.univ.filter fun c => (Finset.univ.filter fun d => beats t d c).card < x.k
  let candQ t := Finset.univ.filter fun c => (Finset.univ.filter fun d => beatsQ t d c).card < x.k
  have hcand (t : ℕ) : candQ t = cand t := by
    have hf (c : Fin x.m) :
        (Finset.univ.filter fun d => beatsQ t d c) = (Finset.univ.filter fun d => beats t d c) := by
      ext d
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hbeats t d c
    simp only [candQ, cand, hf]
  let prob (W : Finset (Fin x.m)) : ℚ :=
    if W = ∅ then 1 else
      ∑ t ∈ Finset.range (x.n + 1),
        ((∏ c ∈ W, (∑ j ∈ Finset.Icc t x.n, pmf c j)) -
          ∏ c ∈ W, (∑ j ∈ Finset.Icc (t + 1) x.n, pmf c j)) *
          ∏ c ∈ Wᶜ, ∑ j ∈ Finset.range (t + 1), pmf c j
  let num (W : Finset (Fin x.m)) : ℤ :=
    if W = ∅ then (∏ c, B c : ℕ) else
      ∑ t ∈ Finset.range (x.n + 1),
        ((∏ c ∈ W, (S c t : ℤ)) - ∏ c ∈ W, (S c (t + 1) : ℤ)) * ∏ c ∈ Wᶜ, (L c t : ℤ)
  let meets (W : Finset (Fin x.m)) :=
    if x.q = 0 then 0 ≤ num W else (x.r : ℤ) * (∏ c, B c : ℕ) ≤ (x.q : ℤ) * num W
  have hmeets (W : Finset (Fin x.m)) : (x.r : ℚ) / x.q ≤ prob W ↔ meets W := by
    simp only [prob, hS, hL]
    exact hval x.r x.q W
  let origBeats (t : ℕ) (d c : Fin x.m) :=
    let U c t := ∑ j ∈ Finset.Icc t x.n, pmf c j
    let D c t := ∑ j ∈ Finset.range (t + 1), pmf c j
    let cmp' u d c := U d u * D c u - U c u * D d u
    (∃ u, t ≤ u ∧ u ≤ x.n ∧ (∀ v, t ≤ v → v < u → cmp' v d c = 0) ∧ 0 < cmp' u d c) ∨
      ((∀ v, t ≤ v → v ≤ x.n → cmp' v d c = 0) ∧ d < c)
  let origCand t := Finset.univ.filter fun c =>
    (Finset.univ.filter fun d => origBeats t d c).card < x.k
  change (∃ t ≤ x.n, (x.r : ℚ) / x.q ≤ prob (origCand t)) ↔
    (∃ t : Fin (x.n + 1), meets (cand t))
  have horig (t : ℕ) : origCand t = candQ t := by
    have hb (d c : Fin x.m) : origBeats t d c ↔ beatsQ t d c := by
      simp only [origBeats, beatsQ, hS, hL, cmpQ]
    have hf (c : Fin x.m) :
        (Finset.univ.filter fun d => origBeats t d c) = (Finset.univ.filter fun d => beatsQ t d c) := by
      ext d
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hb d c
    simp only [origCand, candQ, hf]
  simp only [horig, hcand, hmeets]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨⟨t, by omega⟩, h⟩
  · rintro ⟨t, h⟩
    exact ⟨t, by have := t.isLt; omega, h⟩

end OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1
