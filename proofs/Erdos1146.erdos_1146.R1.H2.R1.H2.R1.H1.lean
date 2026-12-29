import OMAReductions.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private noncomputable def CyclicNew (w : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (range w).filter fun r =>
    r ∉ X ∧ ∃ x ∈ X, ∃ a b : ℕ,
      2 ^ a * 3 ^ b < w ∧ r = (x + 2 ^ a * 3 ^ b) % w

private noncomputable def vacant (n : ℕ) (B : Set ℕ) : Finset ℕ :=
  (Ioc 0 n).filter fun x => x ∉ B

private noncomputable def boundary (n : ℕ) (B : Set ℕ) : Finset ℕ :=
  (Ioc 0 n).filter fun x =>
    x ∉ B ∧ ∃ y a b : ℕ, (y = 0 ∨ y ∈ B) ∧ x = y + 2 ^ a * 3 ^ b

private theorem vacant_card (n : ℕ) (B : Set ℕ) :
    (vacant n B).card = n - ((Ioc 0 n).filter fun x => x ∈ B).card := by
  have h := card_filter_add_card_filter_not (s := Ioc 0 n) (fun x => x ∈ B)
  have hc : (Ioc 0 n).card = n := by simp
  unfold vacant
  omega

private theorem boundary_pos {n : ℕ} {B : Set ℕ} (hv : 0 < (vacant n B).card) :
    0 < (boundary n B).card := by
  obtain ⟨z, hz⟩ := card_pos.mp hv
  have hex : ∃ x : ℕ, 0 < x ∧ x ≤ n ∧ x ∉ B := by
    obtain ⟨hi, hb⟩ := mem_filter.mp hz
    exact ⟨z, (mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2, hb⟩
  obtain ⟨hx, hn, hb⟩ := Nat.find_spec hex
  have prev : Nat.find hex - 1 = 0 ∨ Nat.find hex - 1 ∈ B := by
    by_cases hp : Nat.find hex - 1 = 0
    · exact Or.inl hp
    · right
      by_contra h
      exact (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
        ⟨by omega, by omega, h⟩
  apply card_pos.mpr
  exact ⟨Nat.find hex, mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hx, hn⟩, hb, Nat.find hex - 1, 0, 0, prev, by simp⟩⟩

-- Remove every residue hit by a new endpoint anywhere in the interval.
private noncomputable def bad (n : ℕ) (B : Set ℕ) (w : ℕ) : Finset ℕ :=
  (boundary n B).image fun x => (x - 1) % w

private noncomputable def block (n : ℕ) (B : Set ℕ) (w k : ℕ) : Finset ℕ :=
  (range w).filter fun r => k * w + r + 1 ∈ B ∧ r ∉ bad n B w

private theorem block_sub (n : ℕ) (B : Set ℕ) (w k : ℕ) :
    block n B w k ⊆ range w :=
  filter_subset _ _

private theorem land {n w r j : ℕ} {B : Set ℕ}
    (hr : r < w) (hg : r ∉ bad n B w) (hn : j * w + r + 1 ≤ n)
    {y a b : ℕ} (hy : y ∈ B) (he : j * w + r + 1 = y + 2 ^ a * 3 ^ b) :
    j * w + r + 1 ∈ B := by
  by_contra hb
  apply hg
  apply mem_image.mpr
  refine ⟨j * w + r + 1, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hn⟩,
    hb, y, a, b, Or.inr hy, he⟩, ?_⟩
  simpa using Nat.mul_add_mod_of_lt (a := j) hr

private theorem persist {n w k j r a : ℕ} {B : Set ℕ}
    (hw : w = 2 ^ a) (hk : k ≤ j) (hr : r ∈ block n B w k)
    (hn : j * w + r + 1 ≤ n) : r ∈ block n B w j := by
  obtain ⟨hrange, hb, hg⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨hrange, ?_, hg⟩
  induction j, hk using Nat.le_induction with
  | base => exact hb
  | succ j hj ih =>
    have hjn : j * w + r + 1 ≤ n := by rw [Nat.succ_mul] at hn; omega
    apply land (mem_range.mp hrange) hg hn (ih hjn) (a := a) (b := 0)
    rw [pow_zero, mul_one, ← hw, Nat.succ_mul]
    omega

private theorem first_block {n w : ℕ} {B : Set ℕ} :
    ((Ioc 0 w).filter fun x => x ∈ B).card ≤
      (block n B w 0).card + (bad n B w).card := by
  let f : ℕ → ℕ := fun x => x - 1
  have h := card_le_card_of_injOn (f := f)
    (s := (Ioc 0 w).filter fun x => x ∈ B)
    (t := block n B w 0 ∪ bad n B w) ?_ ?_
  · exact h.trans (card_union_le _ _)
  · intro x hx
    obtain ⟨hi, hb⟩ := mem_filter.mp hx
    obtain ⟨hp, hw⟩ := mem_Ioc.mp hi
    by_cases hg : f x ∈ bad n B w
    · exact mem_union.mpr (Or.inr hg)
    · apply mem_union.mpr
      left
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by dsimp [f]; omega), ?_, hg⟩
      simpa [f, Nat.sub_add_cancel hp] using hb
  · intro x hx y hy he
    have hx0 := (mem_Ioc.mp (mem_filter.mp (show x ∈ _ from hx)).1).1
    have hy0 := (mem_Ioc.mp (mem_filter.mp (show y ∈ _ from hy)).1).1
    dsimp [f] at he
    omega

private theorem cyclic_lift {n w k a : ℕ} {B : Set ℕ}
    (hw : w = 2 ^ a) (hroom : (k + 2) * w ≤ n) :
    CyclicNew w (block n B w k) ⊆
      (block n B w (k + 1) \ block n B w k) ∪ bad n B w := by
  intro r hr
  obtain ⟨hrange, hout, x, hx, u, v, hs, he⟩ := mem_filter.mp hr
  by_cases hg : r ∈ bad n B w
  · exact mem_union.mpr (Or.inr hg)
  apply mem_union.mpr
  left
  refine mem_sdiff.mpr ⟨?_, hout⟩
  have hxw := mem_range.mp (mem_filter.mp hx).1
  have hxB := (mem_filter.mp hx).2.1
  have hrw := mem_range.mp hrange
  rw [add_mul] at hroom
  by_cases hnwrap : x + 2 ^ u * 3 ^ v < w
  · have hr' : r = x + 2 ^ u * 3 ^ v := he.trans (Nat.mod_eq_of_lt hnwrap)
    have hkn : k * w + r + 1 ≤ n := by omega
    have hBn := land hrw hg hkn hxB (a := u) (b := v) (by omega)
    exact persist hw (Nat.le_succ k) (mem_filter.mpr ⟨hrange, hBn, hg⟩)
      (by rw [Nat.add_mul]; omega)
  · have hr' : r = x + 2 ^ u * 3 ^ v - w := by
      rw [he, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    apply mem_filter.mpr
    refine ⟨hrange, ?_, hg⟩
    apply land hrw hg _ hxB (a := u) (b := v)
    · rw [Nat.add_mul]
      omega
    · rw [Nat.add_mul]
      omega

-- An occupied clean residue remains occupied in every later block.
private theorem vacant_bound {n w k m a : ℕ} {B : Set ℕ}
    (hw : w = 2 ^ a) (hwm : 0 < w) (hn : n < (m + 1) * w) :
    (vacant n B).card ≤ k * w + (m + 1) * (w - (block n B w k).card) := by
  let residues := range w \ block n B w k
  let pairs := range (m + 1) ×ˢ residues
  let f : ℕ × ℕ → ℕ := fun z => z.1 * w + z.2 + 1
  have hsub : vacant n B ⊆ Ioc 0 (k * w) ∪ pairs.image f := by
    intro x hx
    obtain ⟨hi, hb⟩ := mem_filter.mp hx
    obtain ⟨hx0, hxn⟩ := mem_Ioc.mp hi
    by_cases hsmall : x ≤ k * w
    · exact mem_union.mpr (Or.inl (mem_Ioc.mpr ⟨hx0, hsmall⟩))
    · let j := (x - 1) / w
      let r := (x - 1) % w
      have hrepr : j * w + r + 1 = x := by
        have hh := Nat.div_add_mod' (x - 1) w
        dsimp [j, r]
        omega
      have hj : j < m + 1 := (Nat.div_lt_iff_lt_mul hwm).mpr (by omega)
      have hr : r < w := Nat.mod_lt _ hwm
      have hkj : k ≤ j := (Nat.le_div_iff_mul_le hwm).mpr (by omega)
      have hnot : r ∉ block n B w k := by
        intro h
        have hh := (mem_filter.mp (persist hw hkj h (hn := hrepr.le.trans hxn))).2.1
        exact hb (hrepr ▸ hh)
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨(j, r), mem_product.mpr ⟨mem_range.mpr hj, mem_sdiff.mpr ⟨mem_range.mpr hr, hnot⟩⟩,
          hrepr⟩))
  calc
    (vacant n B).card ≤ (Ioc 0 (k * w) ∪ pairs.image f).card := card_le_card hsub
    _ ≤ (Ioc 0 (k * w)).card + (pairs.image f).card := card_union_le _ _
    _ ≤ k * w + pairs.card := by
      simpa using Nat.add_le_add_left (card_image_le (s := pairs) (f := f)) (k * w)
    _ = _ := by simp [pairs, residues, card_product, card_sdiff_of_subset (block_sub n B w k)]

private theorem dyadic_lift : H1 := by
  intro q d L hq hd hL
  let J := 2 * L + 1
  let M := 4 * d * (J + 1)
  let T := 2 * (q + L)
  let K := 2 * M * T
  have hJ : 0 < J := by dsimp [J]; omega
  have hM : 0 < M := by dsimp [M]; positivity
  have hT : 0 < T := by dsimp [T]; omega
  have hK : 0 < K := by dsimp [K]; positivity
  have hsmallK : M ≤ K := by dsimp [K]; nlinarith only [hM, hT]
  refine ⟨K, hK, ?_⟩
  intro n B hn density holes hcontra
  let E := (boundary n B).card
  change K * E < n at hcontra
  by_contra hnone
  have gain (a : ℕ) (S : Finset ℕ)
      (hS : S ⊆ range (2 ^ a)) (hl : 2 ^ a ≤ (2 * q) * S.card)
      (hu : 2 ^ a ≤ (4 * d) * (2 ^ a - S.card)) :
      2 ^ a ≤ L * (CyclicNew (2 ^ a) S).card := by
    by_contra! hsmall
    exact hnone ⟨a, S, hS, hl, hu, hsmall⟩
  have hv : n ≤ d * (vacant n B).card := by rwa [vacant_card]
  have hE : 0 < E := boundary_pos (by
    by_contra! h
    simp [show (vacant n B).card = 0 by omega] at hv
    omega)
  have hMn : M ≤ n := by
    have hh := Nat.mul_le_mul_left K hE
    simp only [Nat.succ_eq_add_one, zero_add, mul_one] at hh
    omega
  let a := (n / M).log2
  let w := 2 ^ a
  have hw : 0 < w := by dsimp [w]; positivity
  have hdiv : 0 < n / M := (Nat.le_div_iff_mul_le hM).mpr (by simpa using hMn)
  have hlow : M * w ≤ n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hM).mp (Nat.log2_self_le (Nat.ne_of_gt hdiv))
  have hhigh : n < 2 * M * w := by
    have hh : n / M < w * 2 := by
      simpa [a, w, pow_succ] using (Nat.lt_log2_self (n := n / M))
    have h' := (Nat.div_lt_iff_lt_mul hM).mp hh
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h'
  have hTE : T * E < w := by
    have hh : (2 * M) * (T * E) < (2 * M) * w := by
      simpa only [← mul_assoc, K] using hcontra.trans hhigh
    exact Nat.lt_of_mul_lt_mul_left hh
  have hqE : 2 * q * E ≤ w :=
    (Nat.mul_le_mul_right E (show 2 * q ≤ T by dsimp [T]; omega)).trans hTE.le
  have hLE : 2 * L * E ≤ w :=
    (Nat.mul_le_mul_right E (show 2 * L ≤ T by dsimp [T]; omega)).trans hTE.le
  let X := block n B w
  have hX (k : ℕ) : X k ⊆ range w := block_sub n B w k
  have hxcard (k : ℕ) : (X k).card ≤ w := by simpa using card_le_card (hX k)
  have hbad : (bad n B w).card ≤ E := card_image_le
  have hJroom : J + 1 ≤ M := by
    dsimp [M]
    nlinarith only [hd, hJ]
  have hmono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) : X i ⊆ X j := by
    intro r hr
    have hrw := mem_range.mp (hX i hr)
    have hroom : (j + 1) * w ≤ n :=
      (Nat.mul_le_mul_right w (show j + 1 ≤ M by omega)).trans hlow
    rw [add_mul, one_mul] at hroom
    exact persist rfl hij hr (by omega)
  have huniform (k : ℕ) (hk : k ≤ J) : w ≤ (2 * q) * (X k).card := by
    have hw_n : w ≤ n := by
      exact (by simpa using Nat.mul_le_mul_right w hM : w ≤ M * w).trans hlow
    have hle := density w hw hw_n
    have hfirst : ((Ioc 0 w).filter fun x => x ∈ B).card ≤ (X k).card + E :=
      first_block.trans (Nat.add_le_add (card_le_card (hmono (Nat.zero_le k) hk)) hbad)
    have hh := hle.trans (Nat.mul_le_mul_left q hfirst)
    rw [mul_add] at hh
    rw [mul_assoc] at hqE ⊢
    omega
  let m := n / w
  have hmlow : M ≤ m := (Nat.le_div_iff_mul_le hw).mpr hlow
  have hmw : m * w ≤ n := (Nat.le_div_iff_mul_le hw).mp le_rfl
  have hnhi : n < (m + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self m)
  have hholes (k : ℕ) (hk : k ≤ J) : w ≤ (4 * d) * (w - (X k).card) := by
    by_contra! h
    let z := w - (X k).card
    change (4 * d) * z < w at h
    have hcount : (vacant n B).card ≤ k * w + (m + 1) * z :=
      vacant_bound (hw := rfl) hw hnhi
    have hfirst : (4 * d) * (k * w) ≤ n := by
      calc
        (4 * d) * (k * w) ≤ M * w := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right w (Nat.mul_le_mul_left (4 * d) (by omega))
        _ ≤ n := hlow
    have hrest : (4 * d) * ((m + 1) * z) ≤ 2 * n := by
      calc
        (4 * d) * ((m + 1) * z) ≤ (m + 1) * w := by
          rw [mul_left_comm]
          exact Nat.mul_le_mul_left _ h.le
        _ ≤ (2 * m) * w := Nat.mul_le_mul_right w (by omega)
        _ ≤ 2 * n := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hmw
    have hc := Nat.mul_le_mul_left (4 * d) hcount
    have hv4 := Nat.mul_le_mul_left 4 hv
    rw [mul_add] at hc
    rw [← mul_assoc] at hv4
    omega
  have step (k : ℕ) (hk : k < J) :
      w + (2 * L) * (X k).card ≤ (2 * L) * (X (k + 1)).card := by
    have hroom : (k + 2) * w ≤ n :=
      (Nat.mul_le_mul_right w (show k + 2 ≤ M by omega)).trans hlow
    have hnw := gain a (X k) (hX k) (huniform k hk.le) (hholes k hk.le)
    change w ≤ L * (CyclicNew w (X k)).card at hnw
    have hnew : (CyclicNew w (X k)).card ≤ (X (k + 1)).card - (X k).card + E := by
      calc
        _ ≤ ((X (k + 1) \ X k) ∪ bad n B w).card :=
          card_le_card (cyclic_lift (hw := rfl) hroom)
        _ ≤ _ := by
          apply (card_union_le _ _).trans
          rw [card_sdiff_of_subset (hmono (Nat.le_succ k) (by omega))]
          exact Nat.add_le_add_left hbad _
    have hdif := Nat.sub_add_cancel (card_le_card (hmono (Nat.le_succ k) (by omega)))
    have hmul := Nat.mul_le_mul_left L hnew
    rw [mul_add] at hmul
    have hsum : L * ((X (k + 1)).card - (X k).card) + L * (X k).card =
        L * (X (k + 1)).card := by
      simpa only [mul_add] using congrArg (fun v : ℕ => L * v) hdif
    simp only [mul_assoc] at hLE ⊢
    omega
  -- Small boundary would force more growth than the block can hold.
  have climb (k : ℕ) (hk : k ≤ J) : k * w ≤ (2 * L) * (X k).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := step k (by omega)
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) w).trans (by simpa [add_comm] using hs)
  have htop := (climb J le_rfl).trans (Nat.mul_le_mul_left (2 * L) (hxcard J))
  dsimp [J] at htop
  rw [add_mul, one_mul] at htop
  omega

end OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1.dyadic_lift
